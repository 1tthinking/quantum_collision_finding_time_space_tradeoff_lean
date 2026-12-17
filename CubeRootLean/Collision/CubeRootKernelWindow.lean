module

public import Collision.CubeRootKernelTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Recovering the unweighted change on a logarithmic window

Normalize the integral of the kernel on `[-2L,2L]` by its value at the
unit spectral ratio. Translating this interval by at most `L` changes
only two integrals in the tails. Their lengths are at most `L` and
the integrands are bounded by `12 L exp(-L)`.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real MeasureTheory Set
noncomputable section

def k (t : ℝ) := K (exp t) 1

def windowMass (L : ℝ) : ℝ := ∫ t in (-(2*L))..(2*L), k t

def window (L x : ℝ) : ℝ :=
  (∫ t in (-(2*L))..(2*L), K (exp t) x) / windowMass L

variable {x L y : ℝ}

/-- Measurability and the uniform unit bound suffice at the diagonal. -/
theorem interval_K (hx : 0 < x) (a b : ℝ) :
    IntervalIntegrable (fun t => K (exp t) x) volume a b := by
  have hm : Measurable (fun t => K (exp t) (exp (log x))) := by
    simp_rw [K_exp_eq]
    exact Measurable.ite (measurableSet_singleton (log x)) measurable_const
      ((measurable_id.sub measurable_const).div
        (Real.measurable_sinh.comp (measurable_id.sub measurable_const)))
  rw [exp_log hx] at hm
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => (norm_of_nonneg (K_pos (exp_pos t) hx).le).le.trans
    (K_le_one (exp_pos t) hx)

theorem interval_k (a b : ℝ) : IntervalIntegrable k volume a b :=
  interval_K zero_lt_one a b

theorem k_lower (t : ℝ) : exp (-|t|) ≤ k t := by
  simpa only [exp_zero, sub_zero, k] using K_exp_lower t 0

theorem k_tail {t : ℝ} (ht : 1 ≤ |t|) : k t ≤ 4 * |t| * exp (-|t|) := by
  simpa only [exp_zero, sub_zero, k] using K_exp_tail (t := 0) (x := t) (by simpa using ht)

theorem K_shift (hx : 0 < x) (t : ℝ) : K (exp t) x = k (t - log x) := by
  have he := K_scale hx (exp_pos (t - log x)) zero_lt_one
  rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne', mul_one] at he
  rw [k, exp_sub, exp_log hx]
  exact he

theorem windowMass_lower (hL : 1 ≤ L) : exp (-1) ≤ windowMass L := by
  have hp (t : ℝ) : 0 ≤ k t := (exp_pos _).le.trans (k_lower t)
  calc
    _ = ∫ _t in (0:ℝ)..1, exp (-1) := by simp
    _ ≤ ∫ t in (0:ℝ)..1, k t := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (interval_k _ _) fun t ht => ?_
      exact (exp_le_exp.mpr (neg_le_neg (by rw [abs_of_nonneg ht.1]; exact ht.2))).trans
        (k_lower t)
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) zero_le_one
      (by linarith) (Filter.Eventually.of_forall hp) (interval_k _ _)

theorem windowMass_pos (hL : 1 ≤ L) : 0 < windowMass L :=
  (exp_pos _).trans_le (windowMass_lower hL)

theorem window_bound (hL : 1 ≤ L) (hx : 0 < x) : |window L x| ≤ 4*L*exp 1 := by
  have hl := zero_lt_one.trans_le hL
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(2*L)) (b := 2*L) (f := fun t => K (exp t) x) (C := 1) fun t _ =>
      (norm_of_nonneg (K_pos (exp_pos t) hx).le).le.trans (K_le_one (exp_pos t) hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2*L - -(2*L))] at hi
  rw [window, abs_div, abs_of_pos (windowMass_pos hL), div_le_iff₀ (windowMass_pos hL)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (windowMass_lower hL)
    (by positivity : 0 ≤ 4*L*exp 1))
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  linarith only [hi]

/-- A translated endpoint stays in the region with exponential decay. -/
theorem endpoint_bound (hL : 1 ≤ L) (hy : |y| ≤ L) {a : ℝ} (ha : |a| = 2*L) :
    ‖∫ t in (a-y)..a, k t‖ ≤ 12 * L^2 * exp (-L) := by
  have hl := zero_lt_one.trans_le hL
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 12 * L * exp (-L))
    ?_).trans ?_
  · intro t ht
    have hd : |t-a| ≤ L := by
      have hb := abs_le.mp hy
      rcases mem_uIoc.mp ht with ht | ht <;> rw [abs_le] <;> constructor <;> linarith
    have ht₁ : L ≤ |t| := by
      have h := abs_sub t (t-a)
      rw [sub_sub_cancel, ha] at h
      linarith
    have ht₂ : |t| ≤ 3*L := by
      have h := abs_add_le (t-a) a
      rw [sub_add_cancel, ha] at h
      linarith
    rw [norm_of_nonneg ((exp_pos _).le.trans (k_lower t))]
    exact (k_tail (hL.trans ht₁)).trans
      (mul_le_mul (by linarith) (exp_le_exp.mpr (neg_le_neg ht₁))
        (exp_pos _).le (by positivity))
  · rw [sub_sub_cancel]
    exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 12 * L * exp (-L))).trans_eq
      (by ring)

/-- Translate the interval, then bound the two signed endpoint integrals. -/
theorem window_shift_error (hL : 1 ≤ L) (hy : |y| ≤ L) :
    |(∫ t in (-(2*L)-y)..(2*L-y), k t) - windowMass L| ≤ 24 * L^2 * exp (-L) := by
  have hl := zero_lt_one.trans_le hL
  have ha : |-(2*L)| = 2*L := by rw [abs_neg, abs_of_pos (by positivity)]
  have hb : |2*L| = 2*L := abs_of_pos (by positivity)
  rw [windowMass, ← Real.norm_eq_abs, intervalIntegral.integral_interval_sub_interval_comm
    (interval_k _ _) (interval_k _ _) (interval_k _ _)]
  exact ((norm_sub_le ..).trans (add_le_add (endpoint_bound hL hy ha)
    (endpoint_bound hL hy hb))).trans_eq (by ring)

theorem window_error (hL : 1 ≤ L) (hx : 0 < x) (hlog : |log x| ≤ L) :
    |window L x - 1| ≤ 24 * exp 1 * L^2 * exp (-L) := by
  have hp := windowMass_pos hL
  unfold window
  simp_rw [K_shift hx]
  rw [intervalIntegral.integral_comp_sub_right, div_sub_one hp.ne', abs_div,
    abs_of_pos hp, div_le_iff₀ hp]
  apply (window_shift_error hL hlog).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (windowMass_lower hL)
    (by positivity : 0 ≤ 24 * exp 1 * L^2 * exp (-L)))
  rw [exp_neg 1]
  exact le_of_eq (by field_simp)

end
end Collision.CubeRoot.Kernel
