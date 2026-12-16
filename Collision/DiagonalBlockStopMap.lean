module

public import Collision.DiagonalBlockDegree
public import Collision.SignedLiftContraction

/-! # First visit to an excluded address
The output space has one summand per query slot. The summand includes
only histories from earlier slots, and the record is made before querying. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

def Stop (B Q : Type) : ℕ → Type
  | 0 => Empty
  | n+1 => Stop B Q n ⊕ (Outcomes B n × Q)

instance (B Q : Type) [Fintype B] [Fintype Q] (n : ℕ) : Fintype (Stop B Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Stop B Q n ⊕ (Outcomes B n × Q)))

variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

def keepSector (O : Query X Y Q) (j : X) (v : Q → ℂ) : Q → ℂ :=
  fun q => if O.address q = some j then v q else 0

theorem mass_keep (O : Query X Y Q) (j : X) (v : Q → ℂ) :
    mass (keepSector O j v) = O.sector j v := by
  unfold mass Query.sector
  exact sum_congr rfl (fun q _ => by by_cases h : O.address q = some j <;> simp [keepSector,h])

omit [Fintype Q] in
theorem keep_sub (O : Query X Y Q) (j : X) (v w : Q → ℂ) :
    keepSector O j v - keepSector O j w = keepSector O j (v-w) := by
  funext q
  by_cases h : O.address q = some j <;> simp [keepSector,h]

def stopVector (j : X) (H : X → Y) (v : Q → ℂ) :
    {n : ℕ} → Circuit X Y Q B n → Stop B Q n → ℂ
  | _, .start => fun _ => 0
  | _, .step D O _ => Sum.elim (D.stopVector j H v) (fun u =>
      keepSector O j ((D.avoid j).runSegment v H u.1) u.2)

private theorem stop_add (D : Circuit X Y Q B b) (j : X) (H : X → Y) (v w : Q → ℂ) :
    D.stopVector j H (v+w) = D.stopVector j H v + D.stopVector j H w := by
  induction D with
  | start => exact (zero_add _).symm
  | @step r D O K ih =>
    have h (e : Outcomes B r) : (D.avoid j).runSegment (v+w) H e =
        (D.avoid j).runSegment v H e + (D.avoid j).runSegment w H e :=
      map_add ((D.avoid j).diagSegMap H e) v w
    funext (u : Stop B Q r ⊕ (Outcomes B r × Q))
    rcases u with u|⟨e,q⟩
    · exact congrFun ih u
    · change keepSector O j ((D.avoid j).runSegment (v+w) H e) q =
        keepSector O j ((D.avoid j).runSegment v H e) q + keepSector O j ((D.avoid j).runSegment w H e) q
      by_cases hq : O.address q = some j <;> simp [keepSector,h,hq]

private theorem stop_smul (D : Circuit X Y Q B b) (j : X) (H : X → Y) (c : ℂ) (v : Q → ℂ) :
    D.stopVector j H (c • v) = c • D.stopVector j H v := by
  induction D with
  | start => exact (smul_zero _).symm
  | @step r D O K ih =>
    have h (e : Outcomes B r) : (D.avoid j).runSegment (c • v) H e =
        c • (D.avoid j).runSegment v H e :=
      map_smul ((D.avoid j).diagSegMap H e) c v
    funext (u : Stop B Q r ⊕ (Outcomes B r × Q))
    rcases u with u|⟨e,q⟩
    · exact congrFun ih u
    · change keepSector O j ((D.avoid j).runSegment (c • v) H e) q =
        c • keepSector O j ((D.avoid j).runSegment v H e) q
      by_cases hq : O.address q = some j <;> simp [keepSector,h,hq]

theorem stop_mass (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (j : X) (H : X → Y) (v : Q → ℂ) :
    mass ((D.step O K).stopVector j H v) =
      mass (D.stopVector j H v) + ∑ e, O.sector j ((D.avoid j).runSegment v H e) := by
  change (∑ u : Stop B Q b ⊕ (Outcomes B b × Q), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact congrArg (mass (D.stopVector j H v) + ·)
    (sum_congr rfl fun e _ => mass_keep O j ((D.avoid j).runSegment v H e))

theorem stop_diff (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (j : X) (H G : X → Y) (v : Q → ℂ) :
    mass ((D.step O K).stopVector j G v - (D.step O K).stopVector j H v) =
      mass (D.stopVector j G v - D.stopVector j H v) +
      ∑ e, O.sector j ((D.avoid j).runSegment v G e - (D.avoid j).runSegment v H e) := by
  change (∑ u : Stop B Q b ⊕ (Outcomes B b × Q), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  change mass (keepSector O j ((D.avoid j).runSegment v G e) -
      keepSector O j ((D.avoid j).runSegment v H e)) = _
  rw [keep_sub, mass_keep]

theorem segment_avoid_step (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (j : X) (H : X → Y) (v : Q → ℂ) (e : Outcomes B b) (k : B) :
    ((D.step O K).avoid j).runSegment v H (e,k) =
      K.map k (shiftAt O H (eraseSector O j ((D.avoid j).runSegment v H e))) := by
  apply congrArg (K.map k)
  funext q
  by_cases h : O.address q = some j <;> simp [Collision.diagonal, eraseSector, shiftAt, h, avoid]

/-- The potential consisting of the stopped mass plus twice the squared
distance to the unfiltered path increases at most four times the query mass. -/
private theorem stop_point (O : Query X Y Q) (j : X) (v w : Q → ℂ) :
    O.sector j w + 2 * mass (v - eraseSector O j w) ≤
      2 * mass (v-w) + 4 * O.sector j v := by
  simp only [Query.sector, mass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : O.address q = some j
  · simp only [h, ite_true, Pi.sub_apply, eraseSector, sub_zero]
    have he := norm_add_le (v q) (w q - v q)
    rw [add_sub_cancel, norm_sub_rev] at he
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖v q‖ - ‖v q - w q‖)]
  · simp [eraseSector,h]

variable [Fintype X]

theorem stop_contraction (D : Circuit X Y Q B b) (H : X → Y) (v : Q → ℂ) :
    (∑ j, mass (D.stopVector j H v)) + 2 *
      (∑ j, ∑ e, mass (D.runSegment v H e - (D.avoid j).runSegment v H e)) ≤
    4*b*mass v := by
  induction D with
  | start => simp [stopVector, avoid, filtered, runSegment, mass]
  | @step b D O K ih =>
    let u := D.runSegment v H
    let w (j : X) := (D.avoid j).runSegment v H
    have h (j : X) (e : Outcomes B b) :
        O.sector j (w j e) + 2 * (∑ k, mass ((D.step O K).runSegment v H (e,k) -
          ((D.step O K).avoid j).runSegment v H (e,k))) ≤
        2 * mass (u e - w j e) + 4 * O.sector j (u e) := by
      refine le_trans ?_ (stop_point O j (u e) (w j e))
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp only [segment_avoid_step]
      change (∑ k, mass (K.map k (shiftAt O H (u e)) - K.map k (shiftAt O H (eraseSector O j (w j e))))) ≤ _
      simp_rw [← map_sub]
      exact (K.trace_le _).trans_eq (shift_mass O H (u e - eraseSector O j (w j e)))
    have hs := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun e _ => h j e
    simp only [sum_add_distrib, ← mul_sum, u, w] at hs
    have ht := sum_le_sum (s := univ) fun e _ => O.sum_sector_le (D.runSegment v H e)
    rw [sum_comm] at ht
    have he := ht.trans (D.diagSegment_mass H v)
    simp only [stop_mass, sum_add_distrib]
    change _ + 2*(∑ j, ∑ e : Outcomes B b × B, _) ≤ _
    simp_rw [Fintype.sum_prod_type]
    push_cast
    linarith only [hs, he, ih]

def stopMap (D : Circuit X Y Q B b) (H : X → Y) :
    Register Q →L[ℂ] Register (X × Stop B Q b) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨j,e⟩ => ((↑(√(4*b : ℝ))⁻¹ : ℂ) * D.stopVector j H v.ofLp e)
    map_add' v w := by ext ⟨j,e⟩; simp [stop_add, PiLp.add_apply, mul_add]
    map_smul' c v := by ext ⟨j,e⟩; simp [stop_smul, PiLp.smul_apply]; ring }

theorem stopMap_le (D : Circuit X Y Q B b) (H : X → Y) (v : Register Q) :
    ‖D.stopMap H v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
  simp only [stopMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (√(4*b:ℝ))⁻¹),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (4*b:ℝ)), ← mul_sum]
  rw [← div_eq_inv_mul]
  by_cases hb : b = 0
  · simp [hb]; positivity
  rw [div_le_iff₀' (by positivity)]
  apply le_trans _ (D.stop_contraction H v.ofLp)
  exact le_add_of_nonneg_right (by unfold mass; positivity)

theorem stopMap_diff (D : Circuit X Y Q B b) (G H : X → Y) (v : Register Q) :
    ‖D.stopMap G v - D.stopMap H v‖^2 =
    (∑ j, mass (D.stopVector j G v.ofLp - D.stopVector j H v.ofLp)) / (4*b:ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [stopMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.sub_apply, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (√(4*b:ℝ))⁻¹), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (4*b:ℝ)), ← mul_sum, div_eq_inv_mul, mass, Pi.sub_apply]



omit [Fintype X] in
theorem stopVector_degree (D : Circuit X Y Q B b) (j : X) (v : Q → ℂ) (e : Stop B Q b) :
    (fun H => D.stopVector j H v e) ∈ Degree.atMost X Y ℂ b := by
  induction D with
  | start => exact Degree.constant 0
  | @step r D O K ih =>
    change Stop B Q r ⊕ (Outcomes B r × Q) at e
    rcases e with e | ⟨h,q⟩
    · exact Degree.monotone (Nat.le_succ r) (ih e)
    · change (fun H => keepSector O j ((D.avoid j).runSegment v H h) q) ∈ _
      by_cases he : O.address q = some j
      · simp only [keepSector, he, ite_true]
        exact Degree.monotone (Nat.le_succ r)
          (Degree.postcompose (LinearMap.proj q) ((D.avoid j).segment_oneWord_degree oneWord_id v h))
      · simp only [keepSector, ite_false, he]
        exact (Degree.atMost X Y ℂ _).zero_mem

theorem stopMap_degree (D : Circuit X Y Q B b) : D.stopMap ∈ Degree.atMost X Y _ b := by
  classical
  let W := Register (X × Stop B Q b)
  let β := (EuclideanSpace.basisFun Q ℂ).toBasis
  let C : (Q → W) →ₗ[ℂ] (Register Q →L[ℂ] W) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (β.constr ℂ).toLinearMap
  have hv (v : Register Q) : (fun H => D.stopMap H v) ∈ Degree.atMost X Y W b := by
    apply Degree.postcompose (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
    apply Degree.finite_components
    rintro ⟨j,e⟩
    exact (Degree.atMost X Y ℂ b).smul_mem ((↑(√(4*b : ℝ))⁻¹ : ℂ)) (D.stopVector_degree j v.ofLp e)
  have h := Degree.postcompose C (Degree.finite_components (fun k => hv (β k)))
  have heq (H : X → Y) : C (fun q => D.stopMap H (β q)) = D.stopMap H :=
    congrArg LinearMap.toContinuousLinearMap ((β.constr ℂ).apply_symm_apply (D.stopMap H).toLinearMap)
  simpa only [heq] using h

end
end Collision.Circuit
