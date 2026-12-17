module

public import Collision.CubeRootKernelIntegral
import Mathlib.Tactic

/-! # Normalized moments and a finite derivative recurrence

Index the features by a nonnegative integer a. Their normalization divides
the a-th moment by a factorial. The first recurrence below makes the
derivative skew-symmetric on the finite list of features where both
derivatives are defined. All growth estimates use only triangle inequalities.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real
noncomputable section

/-- Gram entry of the two features with factors (sx)^a / a! and (sy)^b / b!. -/
def w (a b : ℕ) (x y : ℝ) : ℝ :=
  ((a+b).factorial : ℝ) / (a.factorial * (b.factorial : ℝ)) *
    x^a * y^b / (x+y)^(a+b) * K x y

variable {x y : ℝ}

@[simp] theorem w_zero (x y : ℝ) : w 0 0 x y = K x y := by simp [w]

theorem w_recurrence (a b : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (a+1:ℝ) * w (a+1) b x y + (b+1:ℝ) * w a (b+1) x y =
      (a+b+1:ℝ) * w a b x y := by
  unfold w
  rw [show a+1+b = a+b+1 by omega, ← Nat.add_assoc a b 1,
    Nat.factorial_succ (a+b), Nat.factorial_succ a, Nat.factorial_succ b,
    pow_succ x, pow_succ y, pow_succ (x+y)]
  push_cast
  field_simp

/-- Applying the derivative on the left is minus applying it on the right. -/
theorem w_skew (a b : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (a + 1/2:ℝ) * w a b x y - (a+1:ℝ) * w (a+1) b x y =
      -((b + 1/2:ℝ) * w a b x y - (b+1:ℝ) * w a (b+1) x y) := by
  linarith only [w_recurrence a b hx hy]

theorem w_diag (a : ℕ) (hx : 0 < x) :
    w a a x x = ((a+a).choose a : ℝ) / 2^(a+a) := by
  rw [w, K_self, ← Nat.cast_add_choose ℝ, ← two_mul x, mul_pow]
  field_simp
  ring

theorem w_diag_le (a : ℕ) (hx : 0 < x) : w a a x x ≤ 1 := by
  rw [w_diag a hx, div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow (a+a) a

private theorem growth_step (j a : ℕ) :
    (a + 1/2:ℝ) * (2^j * ((a+j).factorial : ℝ) / a.factorial) +
      (a+1:ℝ) * (2^j * ((a+1+j).factorial : ℝ) / (a+1).factorial) ≤
      2^(j+1) * ((a+(j+1)).factorial : ℝ) / a.factorial := by
  have h : (a + 1/2:ℝ) ≤ a + j + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  apply (add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) le_rfl).trans_eq
  rw [show a+1+j = a+j+1 by omega, ← Nat.add_assoc a j 1, Nat.factorial_succ (a+j),
    Nat.factorial_succ a, pow_succ]
  push_cast
  field_simp
  ring

/-- A scalar triangle estimate up to the finite truncation level n. -/
theorem deriv_growth_le {n : ℕ} (u : ℕ → ℕ → ℝ) (h0 : ∀ a ≤ n, u 0 a ≤ 1)
    (hstep : ∀ j a, j+a < n → u (j+1) a ≤
      (a + 1/2:ℝ) * u j a + (a+1:ℝ) * u j (a+1))
    (j a : ℕ) (ha : j+a ≤ n) :
    u j a ≤ 2^j * ((a+j).factorial : ℝ) / a.factorial := by
  induction j generalizing a with
  | zero =>
    have hn : (a.factorial : ℝ) ≠ 0 := by positivity
    simpa [hn] using h0 a (by omega)
  | succ j ih =>
    exact (hstep j a (by omega)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih a (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (ih (a+1) (by omega)) (by positivity))).trans (growth_step j a))

section Normed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (g : ℕ → ℕ → E) (h0 : ∀ a ≤ n, ‖g 0 a‖ ≤ 1)
  (hstep : ∀ j a, j+a < n → g (j+1) a =
    (a + 1/2:ℝ) • g j a - (a+1:ℝ) • g j (a+1))

include h0 hstep

/-- Growth of the j-th derivative of the normalized a-th moment. -/
theorem deriv_growth (j a : ℕ) (ha : j+a ≤ n) :
    ‖g j a‖ ≤ 2^j * ((a+j).factorial : ℝ) / a.factorial := by
  refine deriv_growth_le (fun i b => ‖g i b‖) h0 ?_ j a ha
  intro i b hi
  rw [hstep i b hi]
  apply (norm_sub_le _ _).trans_eq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]

theorem deriv_growth_zero (j : ℕ) (hj : j ≤ n) : ‖g j 0‖ ≤ (2 * (j:ℝ))^j := by
  have h : ‖g j 0‖ ≤ 2^j * (j.factorial : ℝ) := by
    simpa using deriv_growth g h0 hstep j 0 (by omega)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow j)
    (by positivity))

end Normed
end
end Collision.CubeRoot.Kernel
