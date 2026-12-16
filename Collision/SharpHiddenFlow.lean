module
public import Collision.SharpHiddenGrowth
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace Collision.HiddenLift
open Finset

private theorem shearRate (a c R x y : ℝ) (h : a^2 + c^2 ≤ R^2) (hr : 0 ≤ R) :
    2 * c * x * y + 2 * a * y^2 ≤ (R + a) * (x^2 + y^2) := by
  have le : c * (2 * x * y) + a * (y^2 - x^2) ≤ R * (x^2 + y^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc _ ≤ (a^2 + c^2) * (x^2 + y^2)^2 := by
           nlinarith only [sq_nonneg (a * (2 * x * y) - c * (y^2 - x^2))]
         _ ≤ R^2 * (x^2 + y^2)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
         _ = _ := by ring
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The exponential of a triangular cell generator has logarithmic norm
at most half the sum of the mean times the real part and the modulus. -/
theorem shearBound {m k B : ℝ} (hm : 0 < m) (_hk : 0 ≤ k) (he : m^2+k^2 ≤ 1)
    (_hB : 0 ≤ B) (v h : E) (hh : ‖h‖ ≤ k * B) (z : ℂ) :
    ‖v + ((1-Complex.exp (m*z))/(m:ℂ)) • h‖^2 + ‖Complex.exp (m*z)‖^2 * B^2 ≤
      Real.exp (m*z.re + ‖z‖) * (‖v‖^2 + B^2) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let a := m*z.re
  let r := a + ‖z‖
  let q (t : ℝ) := Complex.exp ((m:ℂ)*z*t)
  let u (t : ℝ) := v + ((1-q t)/(m:ℂ)) • h
  let du (t : ℝ) := (-(q t * z)) • h
  let e (t : ℝ) := Real.exp (a*t) * B
  let energy (t : ℝ) := ‖u t‖^2 + e t ^ 2
  let rate (t : ℝ) := 2 * inner ℝ (u t) (du t) + 2 * a * (e t)^2
  have hq (t : ℝ) : ‖q t‖ = Real.exp (a*t) := by
    simp [q, Complex.norm_exp, Complex.mul_re, a]
  have hz : a^2 + (‖z‖*k)^2 ≤ ‖z‖^2 := by
    have ha : z.re^2 ≤ ‖z‖^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
    calc _ ≤ (m^2+k^2) * ‖z‖^2 := by
            dsimp [a]; nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg m)]
         _ ≤ 1 * ‖z‖^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
         _ = _ := one_mul _
  have hd (t : ℝ) : HasDerivAt energy (rate t) t := by
    have hg : HasDerivAt u (du t) t := by
      have hc := ((hasDerivAt_id' t).ofReal_comp.const_mul ((m:ℂ)*z)).cexp
      apply ((((hc.const_sub (1:ℂ)).div_const (m:ℂ)).smul_const h).const_add v).congr_deriv
      dsimp only [du, q]
      congr 1
      have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp; simp
    have ha := (((hasDerivAt_id' t).const_mul a).exp.mul_const B).pow 2
    apply (hg.norm_sq.add ha).congr_deriv
    dsimp only [rate,e]
    ring
  have hr (t : ℝ) : rate t ≤ r * energy t := by
    have hdu : ‖du t‖ ≤ (‖z‖ * k) * e t := by
      simp only [du, norm_smul, norm_neg, norm_mul, hq]
      apply (mul_le_mul_of_nonneg_left hh (by positivity :
        0 ≤ Real.exp (a*t)*‖z‖)).trans_eq
      dsimp only [e]
      ring
    have hin := ((abs_le.mp (abs_real_inner_le_norm (u t) (du t))).2).trans
      (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))
    have hs := shearRate _ _ _ ‖u t‖ (e t) hz (norm_nonneg _)
    dsimp only [rate,r,energy]
    linarith
  have hf (t : ℝ) : HasDerivAt (fun s => Real.exp (-r*s) * energy s)
      (Real.exp (-r*t) * (rate t - r * energy t)) t := by
    apply (((hasDerivAt_id' t).const_mul (-r)).exp.mul (hd t)).congr_deriv
    ring
  have hant := antitone_of_hasDerivAt_nonpos hf (fun t =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hr t)))
  have h01 := hant (show (0:ℝ) ≤ 1 from zero_le_one)
  change Real.exp (-r*1) * energy 1 ≤ Real.exp (-r*0) * energy 0 at h01
  rw [mul_one, Real.exp_neg, mul_zero, Real.exp_zero, one_mul,
    inv_mul_le_iff₀ (Real.exp_pos r)] at h01
  simp only [energy, u, q, e, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.exp_zero, sub_self, zero_div, zero_smul, add_zero, Real.exp_zero, one_mul] at h01
  simpa only [r, a, mul_pow, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using h01

end Collision.HiddenLift
