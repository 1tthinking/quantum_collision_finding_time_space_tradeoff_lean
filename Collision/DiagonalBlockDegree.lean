module

public import Collision.DiagonalBlockEffect

/-! # Degree of the two normalized return effects
A copied oracle word still costs a single coordinate in its query sector.
This avoids the extra degree that would come from an indicator expansion. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

/-- Each output word reads at most one physical word. The chosen coordinate
may depend on the address but not on the table. -/
def OneWord (T : (X → Y) → X → Y) : Prop :=
  ∀ i, ∃ j, ∀ H G, H j = G j → T H i = T G i

omit [DecidableEq X] in
theorem oneWord_id : OneWord (X := X) (Y := Y) id := fun i => ⟨i,fun _ _ e => e⟩

theorem oneWord_update (T : (X → Y) → X → Y) (hT : OneWord T)
    (i j : X) (z : (X → Y) → Y) (hz : ∀ H G, H j = G j → z H = z G) :
    OneWord (fun H => update (T H) i (z H)) := by
  intro k
  by_cases hk : k = i
  · subst k; exact ⟨j, fun H G he => by simp [hz H G he]⟩
  · obtain ⟨j,hj⟩ := hT k
    exact ⟨j, fun H G he => by simpa [update_of_ne hk] using hj H G he⟩

omit [DecidableEq X] in
theorem shift_oneWord_degree (O : Query X Y Q) {T : (X → Y) → X → Y} (hT : OneWord T)
    {g : (X → Y) → Q → ℂ} (hg : g ∈ Degree.atMost X Y (Q → ℂ) b) :
    (fun H => shiftAt O (T H) (g H)) ∈ Degree.atMost X Y (Q → ℂ) (b+1) := by
  classical
  apply Degree.finite_components
  intro q
  let A (H : X → Y) (j : Q) : ℂ := if (O.perm (T H)).symm q = j then 1 else 0
  have hA (j : Q) : (fun H => A H j) ∈ Degree.atMost X Y ℂ 1 := by
    cases hq : O.address q with
    | none =>
      apply Degree.of_depends (s := ∅) (by simp)
      intro H G _; simp [A, Query.perm, hq]
    | some x =>
      obtain ⟨k,hk⟩ := hT x
      apply Degree.of_depends (s := {k}) (by simp)
      intro H G hHG; simp [A, Query.perm, hq, hk H G (hHG k (by simp))]
  let s (j : Q) (H : X → Y) := g H j * A H j
  have hs (j : Q) : s j ∈ Degree.atMost X Y ℂ (b+1) :=
    Degree.bilinear (LinearMap.mul ℂ ℂ) (Degree.postcompose (LinearMap.proj j) hg) (hA j)
  have heq : (∑ j, s j) = fun H => shiftAt O (T H) (g H) q := by
    funext H; simp [s, A, shiftAt]
  exact heq ▸ (Degree.atMost X Y ℂ (b+1)).sum_mem (fun j _ => hs j)

omit [DecidableEq X] in
theorem segment_oneWord_degree (D : Circuit X Y Q B b) {T : (X → Y) → X → Y}
    (hT : OneWord T) (v : Q → ℂ) (e : Outcomes B b) :
    (fun H => D.runSegment v (T H) e) ∈ Degree.atMost X Y (Q → ℂ) b := by
  induction D with
  | start => exact Degree.constant v
  | step D O K ih =>
    rcases e with ⟨e,k⟩
    exact Degree.postcompose (K.map k) (shift_oneWord_degree O hT (ih e))

theorem first_oneWord_degree (D : Circuit X Y Q B b) {T : (X → Y) → X → Y}
    (hT : OneWord T) (v : Q → ℂ) (p : AddressPair X) (z : (X → Y) → Y)
    (hz : OneWord (fun H => update (T H) p.right (z H))) (e : Outcomes B b) :
    (fun H => D.diagFirst v (T H) p (z H) e) ∈ Degree.atMost X Y (Q → ℂ) b := by
  induction D with
  | start => exact (Degree.atMost X Y (Q → ℂ) 0).zero_mem
  | @step r D O K ih =>
    rcases e with ⟨e,k⟩
    let A := Degree.atMost X Y (Q → ℂ) (r+1)
    have h := (D.avoid p.left).segment_oneWord_degree hT v e
    exact Degree.postcompose (K.map k) (A.add_mem (shift_oneWord_degree O hz (ih e))
      (A.sub_mem (shift_oneWord_degree O hz h) (shift_oneWord_degree O hT h)))

theorem after_oneWord_degree (D : Circuit X Y Q B b) {T : (X → Y) → X → Y}
    (hT : OneWord T) (v : Q → ℂ) (p : AddressPair X) (z : (X → Y) → Y)
    (hz : OneWord (fun H => update (T H) p.right (z H))) (e : Outcomes B b) :
    (fun H => D.diagAfter v (T H) p (z H) e) ∈ Degree.atMost X Y (Q → ℂ) b := by
  let A := Degree.atMost X Y (Q → ℂ) b
  exact A.sub_mem (D.first_oneWord_degree hT v p z hz e)
    (A.sub_mem ((D.avoid p.left).segment_oneWord_degree hz v e)
      ((D.avoid p.left).segment_oneWord_degree hT v e))

private theorem after_map_degree (D : Circuit X Y Q B b) {T : (X → Y) → X → Y}
    (hT : OneWord T) (p : AddressPair X) (z : (X → Y) → Y)
    (hz : OneWord (fun H => update (T H) p.right (z H))) :
    (fun H => D.diagAfterMap (T H) p (z H)) ∈ Degree.atMost X Y _ b := by
  classical
  let W := Register (Outcomes B b × Q)
  let β := (EuclideanSpace.basisFun Q ℂ).toBasis
  let C : (Q → W) →ₗ[ℂ] (Register Q →L[ℂ] W) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (β.constr ℂ).toLinearMap
  let M (H : X → Y) := D.diagAfterMap (T H) p (z H)
  have hv (v : Register Q) : (fun H => M H v) ∈ Degree.atMost X Y W b := by
    apply Degree.postcompose (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
    apply Degree.finite_components
    rintro ⟨e,k⟩
    exact Degree.postcompose (LinearMap.proj k) (D.after_oneWord_degree hT v.ofLp p z hz e)
  have h := Degree.postcompose C (Degree.finite_components (fun k => hv (β k)))
  have heq (H : X → Y) : C (fun q => M H (β q)) = M H :=
    congrArg LinearMap.toContinuousLinearMap ((β.constr ℂ).apply_symm_apply (M H).toLinearMap)
  simpa only [heq] using h

omit [DecidableEq X] in
private theorem diagGram_degree {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {T : (X → Y) → Register Q →L[ℂ] W}
    (ht : T ∈ Degree.atMost X Y _ b) : (fun H => gram (T H)) ∈ Degree.atMost X Y _ (2*b) := by
  let V := Register Q
  let comp : (W →L[ℂ] V) →ₗ[ℂ] (V →L[ℂ] W) →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun := fun A => {toFun := fun B => A.comp B
                         map_add' := fun _ _ => by ext x; simp
                         map_smul' := fun _ _ => by ext x; simp}
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  rw [two_mul]
  exact Degree.bilinear comp (Degree.postcompose ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap ht) ht

variable [Fintype X]

theorem diagA1_degree (D : Circuit X Y Q B b) :
    D.diagA1 ∈ Degree.atMost X Y _ (2*b) := by
  let A := Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b)
  have h (p : AddressPair X) : (fun H => gram (D.diagAfterMap H p (H p.left))) ∈ A :=
    diagGram_degree (D.after_map_degree oneWord_id p (fun H => H p.left)
      (oneWord_update id oneWord_id p.right p.left _ (fun _ _ h => h)))
  have heq : D.diagA1 = Complex.ofReal ((4*(b:ℝ)^2)⁻¹) •
      ∑ p : AddressPair X, (fun H => gram (D.diagAfterMap H p (H p.left))) := by
    funext H; simp [diagA1]
  rw [heq]
  exact A.smul_mem _ (A.sum_mem (t := univ) (fun p _ => h p))

theorem diagA0_degree [Fintype Y] (D : Circuit X Y Q B b) :
    D.diagA0 ∈ Degree.atMost X Y _ (2*b) := by
  let A := Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b)
  have h (p : AddressPair X) (z : Y) :
      (fun H => gram (D.diagAfterMap (update H p.left z) p z)) ∈ A := by
    have hu := oneWord_update (Y := Y) id oneWord_id p.left p.left (fun _ => z) (fun _ _ _ => rfl)
    exact diagGram_degree (D.after_map_degree hu p (fun _ => z)
      (oneWord_update _ hu p.right p.right (fun _ => z) (fun _ _ _ => rfl)))
  have heq : D.diagA0 = Complex.ofReal ((4*(b:ℝ)^2)⁻¹) •
      (Complex.ofReal ((Fintype.card Y : ℝ)⁻¹) •
       ∑ p : AddressPair X, ∑ z : Y, (fun H => gram (D.diagAfterMap (update H p.left z) p z))) := by
    funext H; simp [diagA0]
  rw [heq]
  exact A.smul_mem _ (A.smul_mem _ (A.sum_mem (t := univ) (fun p _ =>
    A.sum_mem (t := univ) (fun z _ => h p z))))

end
end Collision.Circuit
