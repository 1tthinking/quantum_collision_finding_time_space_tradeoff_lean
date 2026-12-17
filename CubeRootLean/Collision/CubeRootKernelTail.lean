module

public import Collision.CubeRootKernelLoss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Decay of the common kernel in logarithmic coordinates

On the diagonal the kernel has value one. Away from the diagonal the
formula through the hyperbolic sine gives a uniform positive lower
bound on short intervals and an exponential upper bound on the tails.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real
noncomputable section

theorem K_exp_eq (x t : ℝ) :
    K (exp x) (exp t) = if x = t then 1 else (x-t) / sinh (x-t) := by
  by_cases h : x = t
  · simp [h]
  have hn : exp x ≠ exp t := fun he => h (exp_injective he)
  have he : exp x ^ 2 - exp t ^ 2 =
      exp x * exp t * (exp (x-t) - exp (-(x-t))) := by
    rw [neg_sub, exp_sub, exp_sub]
    field_simp
  rw [K, ite_eq_right hn, ite_eq_right h, ← exp_sub, log_exp, he, sinh_eq,
    show 2 * exp x * exp t * (x-t) = exp x * exp t * ((x-t)*2) by ring,
    mul_div_mul_left _ _ (by positivity : exp x * exp t ≠ 0), div_div_eq_mul_div]

theorem K_exp_abs {x t : ℝ} (h : x ≠ t) :
    K (exp x) (exp t) = |x-t| / sinh |x-t| := by
  rw [K_exp_eq, ite_eq_right h]
  rcases le_total 0 (x-t) with he | he
  · rw [abs_of_nonneg he]
  · rw [abs_of_nonpos he, sinh_neg, neg_div_neg_eq]

private theorem exp_sinh (u : ℝ) :
    exp (-u) * sinh u = (1 - exp (-(u+u))) / 2 := by
  rw [sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, neg_add_cancel, exp_zero,
    ← exp_add, neg_add]

theorem K_exp_lower (x t : ℝ) : exp (-|x-t|) ≤ K (exp x) (exp t) := by
  by_cases h : x = t
  · simp [h]
  have hu := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [K_exp_abs h, le_div_iff₀ (sinh_pos_iff.mpr hu), exp_sinh]
  linarith only [add_one_le_exp (-(|x-t| + |x-t|))]

theorem K_exp_pos (x t : ℝ) : 0 < K (exp x) (exp t) :=
  (exp_pos _).trans_le (K_exp_lower x t)

theorem K_exp_le_one (x t : ℝ) : K (exp x) (exp t) ≤ 1 := by
  by_cases h : x = t
  · simp [h]
  have hu := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [K_exp_abs h, div_le_one (sinh_pos_iff.mpr hu)]
  exact self_le_sinh_iff.mpr hu.le

theorem K_exp_tail {x t : ℝ} (h : 1 ≤ |x-t|) :
    K (exp x) (exp t) ≤ 4 * |x-t| * exp (-|x-t|) := by
  have hu := zero_lt_one.trans_le h
  have hn := sub_ne_zero.mp (abs_pos.mp hu)
  have he : 2 ≤ exp (|x-t| + |x-t|) := by
    linarith only [h, add_one_le_exp (|x-t| + |x-t|)]
  have ht : exp (-(|x-t| + |x-t|)) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  rw [K_exp_abs hn, div_le_iff₀ (sinh_pos_iff.mpr hu), mul_assoc, exp_sinh]
  nlinarith only [mul_le_mul_of_nonneg_left ht hu.le]

theorem K_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < K x y := by
  simpa only [exp_log hx, exp_log hy] using K_exp_pos (log x) (log y)

theorem K_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : K x y ≤ 1 := by
  simpa only [exp_log hx, exp_log hy] using K_exp_le_one (log x) (log y)

end
end Collision.CubeRoot.Kernel
