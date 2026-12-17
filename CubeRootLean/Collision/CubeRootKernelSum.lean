module

public import Collision.CubeRootKernelWindow
import Mathlib.Tactic

/-! # Summing the error of the recovery window

The two weighted sums are respectively the masses of the change and
its conjugation by the two square roots, in their spectral bases.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Real
noncomputable section

variable {x L : ℝ}

private theorem window_global (hL : 1 ≤ L) (hx : 0 < x) :
    (window L x - 1)^2 ≤ (24 * exp 1 * L^2 * exp (-L))^2 *
      (1 + x^2 + (x⁻¹)^2) := by
  let t := 24 * exp 1 * L^2 * exp (-L)
  have hl := zero_lt_one.trans_le hL
  have ht : 0 ≤ t := by unfold t; positivity
  rw [← sq_abs]
  by_cases h : |log x| ≤ L
  · exact (pow_le_pow_left₀ (abs_nonneg _) (window_error hL hx h) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [sq_nonneg x, sq_nonneg x⁻¹]))
  have he : |window L x - 1| ≤ 24 * exp 1 * L^2 := by
    have he := Real.add_one_le_exp 1
    have hh : L ≤ L^2 := by nlinarith
    have hw := (abs_sub (window L x) 1).trans (add_le_add (window_bound hL hx) le_rfl)
    rw [abs_one] at hw
    nlinarith only [hw, mul_le_mul_of_nonneg_left hh (exp_pos 1).le,
      mul_le_mul_of_nonneg_right he hl.le, hL]
  have ht' : |window L x - 1| ≤ t * exp L := by
    unfold t
    rw [mul_assoc _ (exp (-L)), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    exact he
  have hs : exp L ^ 2 ≤ 1 + x^2 + (x⁻¹)^2 := by
    rcases lt_abs.mp (not_le.mp h) with h' | h'
    · have hx' : exp L ≤ x := (exp_le_exp.mpr h'.le).trans_eq (exp_log hx)
      exact (pow_le_pow_left₀ (exp_pos L).le hx' 2).trans (by nlinarith only [sq_nonneg x⁻¹])
    · have hx' : exp L ≤ x⁻¹ := by
        rw [← exp_log (inv_pos.mpr hx), Real.log_inv]
        exact exp_le_exp.mpr h'.le
      exact (pow_le_pow_left₀ (exp_pos L).le hx' 2).trans (by nlinarith only [sq_nonneg x])
  refine (pow_le_pow_left₀ (abs_nonneg _) ht' 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg t)

/-- A bound uniform in the number of eigenvalues. For a change U the
three masses correspond to U C, √M U and M^(-1/2) U R, respectively. -/
theorem window_sum {ι : Type} [Fintype ι] (x w : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hL : 1 ≤ L)
    {a b c : ℝ} (ha : ∑ i, w i ≤ a) (hb : ∑ i, (x i)^2 * w i ≤ b)
    (hc : ∑ i, ((x i)⁻¹)^2 * w i ≤ c) :
    (∑ i, (window L (x i) - 1)^2 * w i) ≤
      (24 * exp 1 * L^2 * exp (-L))^2 * (a + b + c) := by
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (window_global hL (hx i)) (hw i)).trans ?_
  simp only [mul_assoc, add_mul, one_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (sq_nonneg _)

end
end Collision.CubeRoot.Kernel
