module
public import Collision.Tradeoff128
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section
namespace Collision.Tradeoff
open Real Finset
noncomputable section

variable {N S t b d : ℕ}

theorem log_dimension (hd : 0 < d) (hs : d ≤ 2^S) : log d ≤ 0.694 * S := by
  have h : (d : ℝ) ≤ 2^S := by exact_mod_cast hs
  have hu := Real.log_le_log (by positivity) h
  rw [log_pow] at hu
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) S)]

theorem log_growth (hl : Large N S (t+b)) (hw : Window t b)
    (_hd : 0 < d) (hs : d ≤ 2^S) :
    (d:ℝ)*16/(1-0.985^2)/(0.077/(b:ℝ)) ≤ Real.exp (2*(0.407*S-1)) := by
  have ht := hw.positive
  have hb : 0 < b := by have := hw.length; omega
  have hS : (164:ℝ) ≤ S := by exact_mod_cast hl.space
  have hq := hl.uncapped
  rw [five_halves _ (by positivity)] at hq
  have hroot : (4 * √(t:ℝ))^5 ≤ N := by
    rw [mul_pow]
    exact le_trans (mul_le_mul (by linarith : (4:ℝ)^5 ≤ 128*S)
      (pow_le_pow_left₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_add_right t b))) _)
      (by positivity) (by positivity)) hq.le
  have hp : (N:ℝ)^2 ≤ 2^S := by exact_mod_cast hl.registers
  have hw' := Real.log_le_log (by positivity)
    ((pow_le_pow_left₀ (by positivity) hroot 2).trans hp)
  simp only [log_pow, Nat.cast_ofNat] at hw'
  have hs' : (d:ℝ) ≤ 2^S := by exact_mod_cast hs
  calc
    _ ≤ 2^S * 2^9 * (4 * √(t:ℝ)) := by
      refine le_trans (b := (2:ℝ)^S*16/(1-0.985^2)/(0.077/(b:ℝ))) (by gcongr) ?_
      field_simp
      linarith [hw.upper]
    _ ≤ _ := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow]
      norm_num
      linarith only [hS,hw',Real.log_two_lt_d9,
        mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) S)]

theorem slope_growth (S b : ℝ) (hs : 0 ≤ S) (hb : 0 < b) :
    16*(b/0.985)*(0.407*S)/Real.pi ≤ 4*b^2*0.995*(0.53*S/b) := by
  rw [div_le_iff₀ Real.pi_pos]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d4.le hs, hs]

theorem phase_factor (hb : 2400 ≤ b) :
    (((1-0.077/(b:ℝ))/(1+0.077/(b:ℝ)))^(2*b))⁻¹ ≤ 1.362 := by
  have hh : (2400:ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0:ℝ) < b := by linarith
  have hδ : 0.077/(b:ℝ) < 1 := (div_lt_iff₀ hb').mpr (by linarith)
  have hd : 0 < 1 - 0.077/(b:ℝ) := sub_pos.mpr hδ
  rw [← inv_pow, inv_div]
  refine le_trans (b := Real.exp 0.3081) ?_ ?_
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
      (by positivity)) ?_
    have : 0 < (b:ℝ)-0.077 := by linarith
    field_simp
    linarith
  · exact (Real.exp_bound' (x := 0.3081) (by norm_num) (by norm_num) (n := 7) (by decide)).trans
      (by norm_num [sum_range_succ, Nat.factorial])

theorem beta_upper : Real.exp 0.77 ≤ 2.160 :=
  (Real.exp_bound' (x := 0.77) (by norm_num) (by norm_num) (n := 8) (by decide)).trans
    (by norm_num [sum_range_succ, Nat.factorial])


theorem diagX_numeric (hw : Window t b) (hd : 0 < d) (hs : d ≤ 2^S) :
    4*(b:ℝ)^2*(((1-0.077/(b:ℝ))/(1+0.077/(b:ℝ)))^(2*b))⁻¹/(0.077/(b:ℝ)) *
      (Real.log d/0.77 + 2*((Real.exp 0.77-1)/0.77)*(0.077/(b:ℝ))*t*(0.53*S/b)) ≤
      4*(b:ℝ)^2 * (12.9 * S * √(t:ℝ)) := by
  have hb : 0 < b := by have := hw.length; omega
  have ht := hw.positive
  have h1 : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d from hd))
  have h2 : 0 ≤ Real.exp 0.77 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have h3 : 0.077/(b:ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by
    have : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hb)
    linarith)
  have h4 := sub_pos.mpr h3
  calc
    _ ≤ 4*(b:ℝ)^2 * 1.362/(0.077/(b:ℝ)) * (0.694*S/0.77 +
          2*((2.160-1)/0.77)*(0.077/(b:ℝ))*t*(0.53*S/b)) := by
      have he := beta_upper
      have hc := phase_factor hw.length
      have hl := log_dimension hd hs
      gcongr
    _ ≤ _ := by
      have hx : 2419/10000 * (t:ℝ) ≤ (b:ℝ)*√(t:ℝ) := by
        have h := mul_le_mul_of_nonneg_right hw.lower (Real.sqrt_nonneg (t:ℝ))
        rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)] at h
        exact h
      have hy : (b:ℝ)^2 ≤ (b:ℝ)*√(t:ℝ)*0.2421 := by
        linarith [mul_le_mul_of_nonneg_left hw.upper (Nat.cast_nonneg (α := ℝ) b)]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) S),
        mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) S),
        (by positivity : 0 ≤ (S:ℝ)*b*√(t:ℝ))]

