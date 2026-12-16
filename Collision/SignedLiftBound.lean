module

public import Collision.SignedLiftDegree
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Application to positive effects on a complex register. The estimate also
covers subnormalized oracle-dependent inputs and inaccessible histories. -/
@[expose] public section
namespace Collision.SignedLift
open Finset TraceMoment Degree
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]

attribute [local instance low] realSpace realDim

def form (C : (X → Y) → E →L[ℂ] E) (g : (X → Y) → E) : ℝ :=
  𝔼 w, (inner ℂ (C w (g w)) (g w)).re

omit [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] [Nonempty Y] in
private theorem form_field (C : (X → Y) → E →L[ℂ] E) (x : Oracle X Y E) :
    form C x.ofLp =
    ⟪action (fun w => (C w).restrictScalars ℝ) x, x⟫ / (Fintype.card (X → Y) : ℝ) := by
  rw [form, Fintype.expect_eq_sum_div_card, PiLp.inner_apply]
  rfl

omit [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] [Nonempty Y]
  [FiniteDimensional ℂ E] [Fintype X] [DecidableEq X] [Fintype Y] in
private theorem symmetric_real (C : E →L[ℂ] E) (h : C.toLinearMap.IsSymmetric) :
    (C.restrictScalars ℝ).toLinearMap.IsSymmetric := by
  intro x y
  exact congrArg Complex.re (h x y)

/-- Signed lifting on the actual oracle probability space. A candidate bound
may use the positive part of the largest eigenvalue at each oracle. -/
theorem signed_from_degree {S b : ℕ} (hs : 164 ≤ S) (hb : 0 < b)
    (hd : Module.finrank ℂ E ≤ 2^S)
    (C : (X → Y) → E →L[ℂ] E) (hc : ∀ w, (C w).toLinearMap.IsSymmetric)
    (hdg : C ∈ atMost X Y _ (2*b))
    (hu : ∀ g, form C g ≤ (36/5) * q g)
    (hl : ∀ g, -(18 : ℝ) * (q g + b/2 * energy g) ≤ form C g)
    (θ : (X → Y) → ℝ)
    (hθ : ∀ w l, (∀ x, (inner ℂ (C w x) x).re ≤ l * ‖x‖^2) → θ w ≤ max l 0) :
    (𝔼 w, θ w) ≤ 4.05 * b * (S:ℝ) := by
  rcases subsingleton_or_nontrivial E with h|h
  · have hθ' (w) := hθ w 0 (fun x => by rw [Subsingleton.elim x 0]; simp)
    apply (expect_le univ_nonempty (fun w _ => hθ' w)).trans
    simp only [max_self]
    positivity
  have hd' : Module.finrank ℝ E ≤ 2^(S+1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, pow_succ']
    exact Nat.mul_le_mul_left _ hd
  have hn : 0 < (Fintype.card (X → Y) : ℝ) := by exact_mod_cast Fintype.card_pos
  let C' := fun w => (C w).restrictScalars ℝ
  refine signed_bound (ι := Fin (Fintype.card X + 1)) (P := oracleBands X Y E hb) (b := (b:ℝ)) C' (fun w => symmetric_real (C w) (hc w)) θ hθ
    (oracleBands_banded hb C hdg) (oracleBands_constant (X := X) (Y := Y) (E := E) hb)
    (by exact_mod_cast hb) ?_ ?_ hs hd'
  · intro x
    have hz := (hu x.ofLp).trans (mul_le_mul_of_nonneg_left (q_le_cost hb x) (by norm_num))
    rw [form_field, ← mul_div_assoc, div_le_div_iff_of_pos_right hn] at hz
    exact hz
  · intro x
    have he : energy x.ofLp = ‖x‖^2 / (Fintype.card (X → Y) : ℝ) := by
      rw [energy, Fintype.expect_eq_sum_div_card, PiLp.norm_sq_eq_of_L2]
    have hz := (mul_le_mul_of_nonpos_left
      (add_le_add_left (q_le_cost hb x) (b/2 * energy x.ofLp)) (by norm_num : -(18:ℝ) ≤ 0)).trans
      (hl x.ofLp)
    rw [form_field, he, ← mul_div_assoc, ← add_div, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hn] at hz
    exact hz

/-- The difference used with Young parameter 5/4. -/
def signed (A₀ A₁ : (X → Y) → E →L[ℂ] E) (w : X → Y) : E →L[ℂ] E :=
  A₁ w - ((9/4:ℝ) : ℂ) • A₀ w

omit [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] [Nonempty Y]
  [FiniteDimensional ℂ E] [Fintype X] [DecidableEq X] [Fintype Y] in
theorem signed_quad (A₀ A₁ : (X → Y) → E →L[ℂ] E) (w : X → Y) (x : E) :
    (inner ℂ (signed A₀ A₁ w x) x).re =
      (inner ℂ (A₁ w x) x).re - (9/4:ℝ) * (inner ℂ (A₀ w x) x).re := by
  rw [signed, sub_apply, smul_apply, inner_sub_left, Complex.sub_re, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- The signed form has the required degree and upper and lower bounds. -/
theorem of_P3 {S b : ℕ} (hs : 164 ≤ S) (hb : 0 < b)
    (hd : Module.finrank ℂ E ≤ 2^S)
    (A₀ A₁ : (X → Y) → E →L[ℂ] E)
    (h₀ : ∀ w, (A₀ w).IsPositive) (h₁ : ∀ w, (A₁ w).IsPositive)
    (hd₀ : A₀ ∈ atMost X Y _ (2*b)) (hd₁ : A₁ ∈ atMost X Y _ (2*b))
    (hl : ∀ g, form A₀ g ≤ 8 * q g + 4 * b * energy g)
    (hu : ∀ g, form A₁ g ≤ (9/4) * form A₀ g + (36/5) * q g)
    (θ : (X → Y) → ℝ)
    (hθ : ∀ w l, (∀ x, (inner ℂ (signed A₀ A₁ w x) x).re ≤ l * ‖x‖^2) → θ w ≤ max l 0) :
    (𝔼 w, θ w) ≤ 4.05 * b * (S:ℝ) := by
  have he (g) : form (signed A₀ A₁) g = form A₁ g - 9/4 * form A₀ g := by
    simp only [form, signed_quad, expect_sub_distrib, ← mul_expect]
  refine signed_from_degree hs hb hd (signed A₀ A₁) ?_ ?_ ?_ ?_ θ hθ
  · intro w
    exact (h₁ w).isSymmetric.sub ((h₀ w).isSymmetric.smul (Complex.conj_ofReal _))
  · let D := atMost X Y (E →L[ℂ] E) (2*b)
    exact D.sub_mem hd₁ (D.smul_mem ((9/4:ℝ) : ℂ) hd₀)
  · intro g
    rw [he]
    linarith only [hu g]
  · intro g
    rw [he]
    have ha : 0 ≤ form A₁ g := expect_nonneg fun w _ => (h₁ w).re_inner_nonneg_left _
    linarith only [hl g, ha]

/-- Signed lift for a subnormalized input with arbitrary inaccessible histories. -/
theorem on_states {S b : ℕ} (hs : 164 ≤ S) (hb : 0 < b)
    (hd : Module.finrank ℂ E ≤ 2^S)
    (A₀ A₁ : (X → Y) → E →L[ℂ] E)
    (h₀ : ∀ w, (A₀ w).IsPositive) (h₁ : ∀ w, (A₁ w).IsPositive)
    (hd₀ : A₀ ∈ atMost X Y _ (2*b)) (hd₁ : A₁ ∈ atMost X Y _ (2*b))
    (hl : ∀ g, form A₀ g ≤ 8 * q g + 4 * b * energy g)
    (hu : ∀ g, form A₁ g ≤ (9/4) * form A₀ g + (36/5) * q g)
    {J : Type} [Fintype J] (x : (X → Y) → J → E) (hx : ∀ w, ∑ j, ‖x w j‖^2 ≤ 1)
    (hA : (𝔼 w, ∑ j, (inner ℂ (A₀ w (x w j)) (x w j)).re) ≤ 0.51 * b * (S:ℝ)) :
    (𝔼 w, ∑ j, (inner ℂ (A₁ w (x w j)) (x w j)).re) ≤ 5.2 * b * (S:ℝ) := by
  let θ := fun w => ∑ j, (inner ℂ (signed A₀ A₁ w (x w j)) (x w j)).re
  have hθ (w : X → Y) (l : ℝ)
      (h : ∀ y, (inner ℂ (signed A₀ A₁ w y) y).re ≤ l * ‖y‖^2) : θ w ≤ max l 0 := by
    apply (sum_le_sum (s := univ) (fun j _ => (h (x w j)).trans
      (mul_le_mul_of_nonneg_right (le_max_left l 0) (sq_nonneg _)))).trans
    rw [← mul_sum]
    exact mul_le_of_le_one_right (le_max_right _ _) (hx w)
  have h := of_P3 hs hb hd A₀ A₁ h₀ h₁ hd₀ hd₁ hl hu θ hθ
  simp only [θ, signed_quad, sum_sub_distrib, ← mul_sum, expect_sub_distrib, ← mul_expect] at h
  linarith only [h, hA, (by positivity : 0 ≤ (b:ℝ)*S)]


/-- The operator-norm form of (P6), rounded to the budget for one block. -/
theorem norm_bound {S b : ℕ} (hs : 164 ≤ S) (hb : 0 < b)
    (hd : Module.finrank ℂ E ≤ 2^S)
    (A₀ A₁ : (X → Y) → E →L[ℂ] E)
    (h₀ : ∀ w, (A₀ w).IsPositive) (h₁ : ∀ w, (A₁ w).IsPositive)
    (hd₀ : A₀ ∈ atMost X Y _ (2*b)) (hd₁ : A₁ ∈ atMost X Y _ (2*b))
    (hl : ∀ g, form A₀ g ≤ 8 * q g + 4 * b * energy g)
    (hu : ∀ g, form A₁ g ≤ (9/4) * form A₀ g + (36/5) * q g)
    (hA : (𝔼 w, ‖A₀ w‖) ≤ 0.51 * b * (S:ℝ)) :
    (𝔼 w, ‖A₁ w‖) ≤ 5.2 * b * (S:ℝ) := by
  let θ w := ‖A₁ w‖ - 9/4 * ‖A₀ w‖
  have hθ (w : X → Y) (l : ℝ)
      (h : ∀ y, (inner ℂ (signed A₀ A₁ w y) y).re ≤ l * ‖y‖^2) : θ w ≤ max l 0 := by
    unfold θ
    rw [sub_le_iff_le_add, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (h₁ w).isSymmetric]
    apply ciSup_le
    intro x
    have hn : 0 ≤ max l 0 + 9/4 * ‖A₀ w‖ :=
      add_nonneg (le_max_right _ _) (by positivity)
    by_cases hx : x = 0
    · simpa [hx] using hn
    have hₓ := pow_pos (norm_pos_iff.mpr hx) 2
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_of_nonneg (div_nonneg ((h₁ w).re_inner_nonneg_left x) hₓ.le), div_le_iff₀ hₓ]
    have ha : (inner ℂ (A₀ w x) x).re ≤ ‖A₀ w‖ * ‖x‖^2 := by
      refine (RCLike.re_le_norm (inner ℂ (A₀ w x) x)).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((A₀ w).le_opNorm x) (norm_nonneg _)
    have hs := (h x).trans (mul_le_mul_of_nonneg_right (le_max_left l 0) hₓ.le)
    rw [signed_quad] at hs
    change (inner ℂ (A₁ w x) x).re ≤ _
    linarith
  have h := of_P3 hs hb hd A₀ A₁ h₀ h₁ hd₀ hd₁ hl hu θ hθ
  simp only [θ, expect_sub_distrib, ← mul_expect] at h
  linarith only [h, hA, (by positivity : 0 ≤ (b:ℝ)*S)]

end
end Collision.SignedLift
