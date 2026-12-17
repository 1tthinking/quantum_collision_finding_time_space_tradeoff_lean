module

public import Collision.CubeRootKernelError
public import Collision.CubeRootKernelDerivative
import Mathlib.Tactic

/-! # Finite interpolation for moment vectors

The moment identity transfers one derivative from one factor of a Gram
entry to the other. At order n the proof needs moments only through n.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {M δ : ℝ} (v : ℕ → E)

/-- The j-th logarithmic derivative of the a-th moment. -/
def momentDeriv : ℕ → ℕ → E
  | 0, a => v a
  | j+1, a => (a+1/2:ℝ) • momentDeriv j a - (a+1:ℝ) • momentDeriv j (a+1)

theorem momentDeriv_succ (j a : ℕ) :
    momentDeriv v (j+1) a =
      (a+1/2:ℝ) • momentDeriv v j a - (a+1:ℝ) • momentDeriv v j (a+1) := by
  rw [momentDeriv]

theorem momentDeriv_growth (hbound : ∀ a ≤ n, ‖v a‖ ≤ M) (hM : 0 < M) :
    ‖momentDeriv v n 0‖ ≤ (2*(n:ℝ))^n * M := by
  let g (j a : ℕ) := M⁻¹ • momentDeriv v j a
  have h0 (a : ℕ) (ha : a ≤ n) : ‖g 0 a‖ ≤ 1 := by
    unfold g
    rw [momentDeriv, norm_smul, Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul, div_le_one hM]
    exact hbound a ha
  have hs (j a : ℕ) (_ : j+a < n) :
      g (j+1) a = (a+1/2:ℝ) • g j a - (a+1:ℝ) • g j (a+1) := by
    unfold g
    rw [momentDeriv_succ, smul_sub, smul_comm M⁻¹, smul_comm M⁻¹]
  have h := deriv_growth_zero g h0 hs n le_rfl
  unfold g at h
  rwa [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ hM] at h

variable (hskew : ∀ a b : ℕ, a < n → b < n →
    (a+1/2:ℝ) * ⟪v a, v b⟫ - (a+1:ℝ) * ⟪v (a+1), v b⟫ =
      -((b+1/2:ℝ) * ⟪v a, v b⟫ - (b+1:ℝ) * ⟪v a, v (b+1)⟫))

include hskew

theorem momentDeriv_skew (i j a b : ℕ) (ha : i+a < n) (hb : j+b < n) :
    ⟪momentDeriv v (i+1) a, momentDeriv v j b⟫ =
      -⟪momentDeriv v i a, momentDeriv v (j+1) b⟫ := by
  induction i generalizing a with
  | zero =>
    induction j generalizing b with
    | zero =>
      rw [momentDeriv_succ v 0 a, momentDeriv_succ v 0 b,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right]
      exact hskew a b (by omega) (by omega)
    | succ j ih =>
      rw [momentDeriv_succ v j b, momentDeriv_succ v (j+1) b]
      simp only [inner_sub_right, real_inner_smul_right, ih b (by omega), ih (b+1) (by omega)]
      ring
  | succ i ih =>
    rw [momentDeriv_succ v i a, momentDeriv_succ v (i+1) a]
    simp only [inner_sub_left, real_inner_smul_left, ih a (by omega), ih (a+1) (by omega)]
    ring

/-- Interpolate the first weighted moment using only a finite Gram table. -/
theorem sequence_interpolation (hbound : ∀ a ≤ n, ‖v a‖ ≤ M) (hn : 0 < n) (hd : 0 < δ)
    (hM : M ≤ exp (n:ℝ) * δ) :
    4 * ‖v 1‖^2 ≤ (1 + 16*((n:ℝ)*exp 1)^2) * (‖v 0‖^2 + δ^2) := by
  have hu := momentDeriv_growth v (n := n) (fun a ha => (hbound a ha).trans hM) (by positivity)
  have hc (j : ℕ) (hj : j+1 < n) :
      ‖momentDeriv v (j+1) 0‖^2 ≤ ‖momentDeriv v j 0‖ * ‖momentDeriv v (j+2) 0‖ := by
    rw [← real_inner_self_eq_norm_sq,
      momentDeriv_skew v hskew j (j+1) 0 0 (by omega) (by omega)]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h1 : ‖momentDeriv v 1 0‖ ≤ 2*n*exp 1 * max ‖v 0‖ δ := by
    apply interpolation_finite (fun j => ‖momentDeriv v j 0‖) hn (by positivity)
      (le_max_left _ _) (fun _ => norm_nonneg _) hc
    apply hu.trans
    rw [mul_pow _ (exp 1), ← exp_nat_mul, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hb : max ‖v 0‖ δ ^ 2 ≤ ‖v 0‖^2 + δ^2 := by
    rcases le_total ‖v 0‖ δ with ht|ht
    · rw [max_eq_right ht]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left ht]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have h := momentDeriv_skew v hskew 0 0 0 0 (by omega) (by omega)
  rw [real_inner_comm (momentDeriv v 0 0) (momentDeriv v 1 0)] at h
  have h0 : ⟪v 0, momentDeriv v 1 0⟫ = 0 := by
    change ⟪momentDeriv v 0 0, momentDeriv v 1 0⟫ = 0
    linarith only [h]
  have he : v 0 - (2:ℝ) • momentDeriv v 1 0 = (2:ℝ) • v 1 := by
    norm_num [momentDeriv]
    module
  calc
    _ = ‖(2:ℝ) • v 1‖^2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    _ = ‖v 0‖^2 + 4 * ‖momentDeriv v 1 0‖^2 := by
      rw [← he, norm_sub_sq_real, real_inner_smul_right, h0,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    _ ≤ _ := by linarith only [h3, sq_nonneg δ]

end
end Collision.CubeRoot.Kernel
