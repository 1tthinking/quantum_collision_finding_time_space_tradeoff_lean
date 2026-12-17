module

public import Collision.CubeRootScalarIntegral
import Mathlib.Tactic

/-! # A common rational kernel for the two pinching errors

The positive kernel `K` is the Gram kernel for the functions
`s ↦ x √s / (s + x²)` in the measure `ds/s`. The kernel `H` is the squared
distance for the corresponding resolvents `s ↦ x² / (s + x²)`. A
square-root identity allows the first squared distance to be replaced by
the same Gram kernel that occurs in the second error.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Finset
noncomputable section

def K (x y : ℝ) : ℝ :=
  if x = y then 1 else 2*x*y*log (x/y)/(x^2-y^2)

def H (x y : ℝ) : ℝ :=
  if x = y then 0 else 2*(x^2+y^2)*log (x/y)/(x^2-y^2) - 2

@[simp] theorem K_self (x : ℝ) : K x x = 1 := by simp [K]
@[simp] theorem H_self (x : ℝ) : H x x = 0 := by simp [H]

variable {x y : ℝ}

private theorem sq_diff_ne (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : x^2-y^2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h)

theorem H_eq (hx : 0 < x) (hy : 0 < y) :
    H x y = (x/y + y/x) * K x y - 2 := by
  by_cases h : x = y
  · subst y
    simp [div_self hx.ne']
    norm_num
  simp only [H, K, ite_eq_right h]
  have hs := sq_diff_ne hx hy h
  field_simp

theorem K_symm (hx : 0 < x) (hy : 0 < y) : K x y = K y x := by
  by_cases h : x = y
  · rw [h]
  simp only [K, ite_eq_right h, ite_eq_right (Ne.symm h), log_div hx.ne' hy.ne',
    log_div hy.ne' hx.ne']
  have hs := sq_diff_ne hx hy h
  have ht := sq_diff_ne hy hx (Ne.symm h)
  field_simp
  ring

theorem H_symm (hx : 0 < x) (hy : 0 < y) : H x y = H y x := by
  rw [H_eq hx hy, H_eq hy hx, K_symm hx hy, add_comm (x/y)]

theorem K_scale {a : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    K (a*x) (a*y) = K x y := by
  by_cases h : x = y
  · simp [h]
  have h' : a*x ≠ a*y := fun he => h (mul_left_cancel₀ ha.ne' he)
  simp only [K, ite_eq_right h', ite_eq_right h, mul_div_mul_left _ _ ha.ne']
  rw [mul_pow, mul_pow, ← mul_sub]
  have hs := sq_diff_ne hx hy h
  field_simp

theorem H_scale {a : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    H (a*x) (a*y) = H x y := by
  rw [H_eq (mul_pos ha hx) (mul_pos ha hy), H_eq hx hy, K_scale ha hx hy,
    mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ ha.ne']

/-- The cross coefficient in the two weighted errors recovers the
logarithm of the squared spectral ratio. -/
theorem H_K_log (hx : 0 < x) (hy : 0 < y) :
    H x y + 2 - 2*(y/x)*K x y = 2*log (x/y) := by
  by_cases h : x = y
  · subst y
    norm_num [div_self hx.ne']
  simp only [H, K, ite_eq_right h]
  have hs := sq_diff_ne hx hy h
  field_simp
  ring

/-- Splitting off a Gram distance leaves another squared distance at the
square roots of the spectral ratios. -/
theorem H_split (hx : 0 < x) (hy : 0 < y) :
    H x y = 2 * (1 - K x y) + 2 * H (√x) (√y) := by
  by_cases h : x = y
  · subst y
    norm_num
  have hn : √x ≠ √y := fun e => h ((sqrt_inj hx.le hy.le).mp e)
  have hs := sq_diff_ne hx hy h
  have ht := sub_ne_zero.mpr h
  simp only [H, K, ite_eq_right h, ite_eq_right hn, sq_sqrt hx.le, sq_sqrt hy.le,
    ← Real.sqrt_div hx.le, Real.log_sqrt (div_nonneg hx.le hy.le)]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

/-- For a centered family, the Gram quadratic form is bounded by the
negative half of the squared-distance form. -/
theorem sum_K_le (x : ι → ℝ) (A : ι → ι → ℝ) (hx : ∀ i, 0 < x i)
    (hneg : (∑ i, ∑ j, H (√(x i)) (√(x j)) * A i j) ≤ 0)
    (hzero : ∑ i, ∑ j, A i j = 0) :
    (∑ i, ∑ j, K (x i) (x j) * A i j) ≤
      -(1/2) * (∑ i, ∑ j, H (x i) (x j) * A i j) := by
  have he : (∑ i, ∑ j, H (x i) (x j) * A i j) =
      2 * ((∑ i, ∑ j, A i j) - ∑ i, ∑ j, K (x i) (x j) * A i j) +
      2 * ∑ i, ∑ j, H (√(x i)) (√(x j)) * A i j := by
    simp only [← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [H_split (hx i) (hx j)]
    ring
  linarith only [he, hneg, hzero]

/-- The same positive kernel controls both discrepancies with constant
one. The identity for the loss can be checked separately in eigenbases. -/
theorem sum_K_le_loss (x : ι → ℝ) (A B : ι → ι → ℝ) {d : ℝ} (hx : ∀ i, 0 < x i)
    (hneg : (∑ i, ∑ j, H (√(x i)) (√(x j)) * A i j) ≤ 0)
    (hzero : ∑ i, ∑ j, A i j = 0)
    (hd : -(1/2) * (∑ i, ∑ j, H (x i) (x j) * A i j) +
      (∑ i, ∑ j, K (x i) (x j) * B i j) = d) :
    (∑ i, ∑ j, K (x i) (x j) * A i j) + (∑ i, ∑ j, K (x i) (x j) * B i j) ≤ d :=
  (add_le_add (sum_K_le x A hx hneg hzero) le_rfl).trans_eq hd

end
end Collision.CubeRoot.Kernel
