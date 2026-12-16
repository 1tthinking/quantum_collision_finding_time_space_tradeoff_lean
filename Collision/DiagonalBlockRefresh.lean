module

public import Collision.SharpHiddenRefresh
public import Collision.Anova

/-! # Complex uniform refresh on low-degree scalar functions
Each address contributes an orthogonal splitting into its mean and centered
part. The complex multiplier acts only on the latter, which decreases the
degree counted on the unprocessed addresses by one. -/
@[expose] public section
namespace Collision.HiddenLift
open Finset Function Degree
open scoped BigOperators
noncomputable section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

private def term (s : Finset X) (z : ℂ) (j : X) (a b : Y) : ℂ :=
  if j ∈ s then entry (fun _ => 1) z a b else if a=b then 1 else 0

private def smooth (s : Finset X) (z : ℂ) : ((X → Y) → ℂ) →ₗ[ℂ] ((X → Y) → ℂ) where
  toFun f G := ∑ H, (∏ j, term s z j (G j) (H j)) * f H
  map_add' f g := by ext G; simp [mul_add,sum_add_distrib]
  map_smul' c f := by ext G; simp [mul_sum,mul_left_comm _ c]

omit [Nonempty Y] in
private theorem smooth_empty (z : ℂ) (f : (X → Y) → ℂ) : smooth ∅ z f = f := by
  funext G
  simp only [smooth,LinearMap.coe_mk, AddHom.coe_mk, term, notMem_empty, ite_false,
    Fintype.prod_ite_zero, prod_const_one, ← funext_iff, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

private theorem smooth_insert {i : X} {s : Finset X} (hi : i ∉ s) (z : ℂ) (f : (X → Y) → ℂ) :
    smooth (insert i s) z f =
    average i (smooth s z f) + Complex.exp z • center i (smooth s z f) := by
  funext G
  simp only [center, average, smooth,LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    expect_sum_comm, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun H _ => ?_
  let k := (∏ j ∈ univ.erase i, term s z j (G j) (H j))
  have h₁ (y : Y) :
      (∏ j, term s z j (update G i y j) (H j)) = k * (if y=H i then 1 else 0) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    · simp [term,hi]
  have h₂ : (∏ j, term (insert i s) z j (G j) (H j)) =
      k * entry (fun _ => 1) z (G i) (H i) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => by simp [term, (mem_erase.mp hj).1]
    · simp [term]
  have h₃ := h₁ (G i)
  rw [update_eq_self] at h₃
  rw [h₂, h₃]
  simp only [h₁, Fintype.expect_eq_sum_div_card, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp [entry]
  split <;> ring

private theorem smooth_average (s : Finset X) (z : ℂ) (i : X) (f : (X → Y) → ℂ) :
    average i (smooth s z f) = smooth s z (average i f) := by
  induction s using Finset.induction_on with
  | empty => simp only [smooth_empty]
  | @insert j s hj ih =>
    simp only [smooth_insert hj,map_add, map_smul, average_comm i j, ← center_average_comm i j, ih]

private theorem smooth_energy {i : X} {s : Finset X} (hi : i ∉ s) (z : ℂ) (f : (X → Y) → ℂ) :
    energy (smooth (insert i s) z f) =
    Real.exp (2*z.re) * energy (smooth s z (center i f)) + energy (smooth s z (average i f)) := by
  have haa (g : (X → Y) → ℂ) : average i (average i g) = average i g := by
    funext H
    change (𝔼 y, average i g (update H i y)) = _
    simp [average_update]
  have ha : average i (smooth (insert i s) z f) = smooth s z (average i f) := by
    rw [smooth_insert hi, map_add, map_smul, haa]
    simp only [center,LinearMap.sub_apply,LinearMap.id_apply,map_sub,haa,sub_self,smul_zero,
      add_zero,smooth_average]
  have hc : center i (smooth (insert i s) z f) = Complex.exp z • smooth s z (center i f) := by
    change smooth (insert i s) z f - average i (smooth (insert i s) z f) = _
    rw [ha,smooth_insert hi,smooth_average]
    simp only [center,LinearMap.sub_apply,LinearMap.id_apply,map_sub,smooth_average]
    abel
  rw [← energy_split i,ha,hc]
  simp only [energy,Pi.smul_apply,norm_smul,mul_pow,Complex.norm_exp,← mul_expect, two_mul,
    Real.exp_add,← sq]

private theorem smooth_energy_bound (s : Finset X) (d : ℕ) (z : ℂ) {f : (X → Y) → ℂ}
    (hf : f ∈ within s d) :
    energy (smooth s z f) ≤ Real.exp (2*d*max z.re 0) * energy f := by
  induction s using Finset.induction_on generalizing d f with
  | empty =>
    rw [smooth_empty]
    exact le_mul_of_one_le_left (by unfold energy; positivity)
      (Real.one_le_exp (by positivity))
  | @insert i s hi ih =>
    rw [smooth_energy hi]
    have ha := ih d (average_within s i d hf)
    rw [← energy_split i f, mul_add]
    refine add_le_add ?_ ha
    cases d with
    | zero => simp [center_zero_degree hi hf,energy]
    | succ d =>
      have hc := ih d (center_within hi d hf)
      apply (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans
      rw [← mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (by unfold energy; positivity)
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [le_max_left z.re 0]

theorem uniform_refresh {d : ℕ} {f : (X → Y) → ℂ} (hf : f ∈ atMost X Y ℂ d) (z : ℂ) :
    (𝔼 G, ‖refresh (fun _ => 1) z f G‖^2) ≤ Real.exp (2*d*max z.re 0) * energy f := by
  have hw : f ∈ within univ d := by simpa only [within,inter_univ,atMost] using hf
  simpa only [energy,smooth,LinearMap.coe_mk,AddHom.coe_mk,term,mem_univ,ite_true,refresh] using
    smooth_energy_bound univ d z hw

end
end Collision.HiddenLift
