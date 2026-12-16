module

public import Collision.DiagonalBlock
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Isometric completion of a query circuit
At each instrument, the unused probability is coherently routed into a
new failure branch. The failure subspace skips all further queries. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators ComplexOrder
noncomputable section
variable {X Y Q B : Type} [Fintype Q] [Fintype B] {b : ℕ}

def live (v : Q → ℂ) : Q ⊕ Q → ℂ := Sum.elim v 0
def lost (v : Q → ℂ) : Q ⊕ Q → ℂ := Sum.elim 0 v

@[simp] theorem live_mass (v : Q → ℂ) : mass (live v) = mass v := by
  simp [mass, live, Fintype.sum_sum_type]

@[simp] theorem lost_mass (v : Q → ℂ) : mass (lost v) = mass v := by
  simp [mass, lost, Fintype.sum_sum_type]

private def activeMap (K : Instrument Q Q B) : Register Q →L[ℂ] Register (B × Q) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨k,q⟩ => K.map k v.ofLp q
    map_add' v w := by ext ⟨k,q⟩; simp [PiLp.add_apply]
    map_smul' c v := by ext ⟨k,q⟩; simp [PiLp.smul_apply] }

private theorem activeMap_sq (K : Instrument Q Q B) (v : Register Q) :
    ‖activeMap K v‖^2 = ∑ k, mass (K.map k v.ofLp) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

theorem defect_exists (K : Instrument Q Q B) :
    ∃ M : (Q → ℂ) →ₗ[ℂ] (Q → ℂ), ∀ v, (∑ k, mass (K.map k v)) + mass (M v) = mass v := by
  let A := activeMap K
  let C := 1 - gram A
  have hc (v : Register Q) :
      (inner ℂ (C v) v).re = ‖v‖^2 - ∑ k, mass (K.map k v.ofLp) := by
    simp only [C, A, sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
      gram_quad, activeMap_sq]
    exact congrArg (· - _) (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  have hp : 0 ≤ C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨ContinuousLinearMap.isPositive_one.isSymmetric.sub
      (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSymmetric, fun v => ?_⟩
    change 0 ≤ (inner ℂ (C v) v).re
    rw [hc, PiLp.norm_sq_eq_of_L2]
    exact sub_nonneg.mpr (K.trace_le _)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  let E := WithLp.linearEquiv 2 ℂ (Q → ℂ)
  use E.toLinearMap.comp (R.toLinearMap.comp E.symm.toLinearMap)
  intro v
  have h := hc (E.symm v)
  rw [hR] at h
  change (inner ℂ (gram R (E.symm v)) (E.symm v)).re = _ at h
  rw [gram_quad, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  change mass (R (E.symm v)).ofLp = mass v - ∑ k, mass (K.map k v) at h
  exact add_eq_of_eq_sub' h

def dilatedQuery (O : Query X Y Q) : Query X Y (Q ⊕ Q) where
  address := Sum.elim O.address (fun _ => none)
  shift y := Equiv.sumCongr (O.shift y) (Equiv.refl Q)
  address_shift y q := by cases q <;> simp [O.address_shift]

def defectBranch (K : Instrument Q Q B) (k : B ⊕ Bool) :
    ((Q ⊕ Q) → ℂ) →ₗ[ℂ] ((Q ⊕ Q) → ℂ) where
  toFun v := match k with
    | .inl a => live (K.map a (fun q => v (.inl q)))
    | .inr false => lost ((defect_exists K).choose (fun q => v (.inl q)))
    | .inr true => lost (fun q => v (.inr q))
  map_add' v w := by
    have h : (fun q : Q => (v+w) (.inl q)) =
        (fun q => v (.inl q)) + fun q => w (.inl q) := rfl
    cases k with
    | inl a => simp only [h, map_add]; funext q; cases q <;> simp [live]
    | inr a => cases a <;> simp only [h, map_add] <;> funext q <;> cases q <;> simp [lost]
  map_smul' c v := by
    have h : (fun q : Q => (c • v) (.inl q)) = c • fun q => v (.inl q) := rfl
    cases k with
    | inl a => simp only [h, map_smul]; funext q; cases q <;> simp [live]
    | inr a => cases a <;> simp only [h, map_smul] <;> funext q <;> cases q <;> simp [lost]

theorem defectBranch_mass (K : Instrument Q Q B) (v : Q ⊕ Q → ℂ) :
    ∑ k, mass (defectBranch K k v) = mass v := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [defectBranch, LinearMap.coe_mk, AddHom.coe_mk, live_mass, lost_mass]
  rw [add_comm (mass (fun q : Q => v (.inr q))), ← add_assoc,
    (defect_exists K).choose_spec]
  simp only [mass, Fintype.sum_sum_type]

def dilatedInstrument (K : Instrument Q Q B) : Instrument (Q ⊕ Q) (Q ⊕ Q) (B ⊕ Bool) where
  map := defectBranch K
  trace_le v := (defectBranch_mass K v).le

def dilated : {n : ℕ} → Circuit X Y Q B n → Circuit X Y (Q ⊕ Q) (B ⊕ Bool) n
  | _, .start => .start
  | _, .step D O K => D.dilated.step (dilatedQuery O) (dilatedInstrument K)

theorem dilated_mass_all (D : Circuit X Y Q B b) (v : Q ⊕ Q → ℂ) (H : X → Y) :
    (∑ e, mass (D.dilated.runSegment v H e)) = mass v := by
  induction D with
  | start => change ∑ _e : PUnit, mass v = _; simp
  | @step b D O K ih =>
    change (∑ u : Outcomes (B ⊕ Bool) b × (B ⊕ Bool),
      mass (defectBranch K u.2 (shiftAt (dilatedQuery O) H (D.dilated.runSegment v H u.1)))) = _
    rw [Fintype.sum_prod_type]
    simp_rw [defectBranch_mass, shift_mass]
    exact ih

theorem dilated_mass (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    (∑ e, mass (D.dilated.runSegment (live v) H e)) = mass v :=
  (D.dilated_mass_all _ _).trans (live_mass _)



def dilatedHistory (B : Type) : (n : ℕ) → Outcomes B n ↪ Outcomes (B ⊕ Bool) n
  | 0 => Function.Embedding.refl PUnit
  | n+1 => (dilatedHistory B n).prodMap (Function.Embedding.inl)

theorem dilated_live (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) (e : Outcomes B b) :
    D.dilated.runSegment (live v) H (dilatedHistory B b e) = live (D.runSegment v H e) := by
  induction D with
  | start => rfl
  | @step b D O K ih =>
    rcases e with ⟨e,k⟩
    let f := D.dilated.runSegment (live v) H (dilatedHistory B b e)
    change live (K.map k (fun q => f (((dilatedQuery O).perm H).symm (.inl q)))) = _
    have he (q : Q) :
        f (((dilatedQuery O).perm H).symm (.inl q)) =
        D.runSegment v H e ((O.perm H).symm q) := by
      cases h : O.address q <;> simp [f, dilatedQuery, Query.perm, h, ih, live]
    simp_rw [he]
    rfl

theorem dilated_change (D : Circuit X Y Q B b) (v : Q → ℂ) (H G : X → Y) :
    (∑ e, mass (D.runSegment v H e - D.runSegment v G e)) ≤
      ∑ e, mass (D.dilated.runSegment (live v) H e - D.dilated.runSegment (live v) G e) := by
  let f (e : Outcomes (B ⊕ Bool) b) :=
    mass (D.dilated.runSegment (live v) H e - D.dilated.runSegment (live v) G e)
  have h := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (univ.map (dilatedHistory B b)))
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [sum_map] at h
  apply le_trans _ h
  refine sum_le_sum fun e _ => ?_
  simp only [f, dilated_live]; simp [live, mass, Fintype.sum_sum_type]

end
end Collision.Circuit
