module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

def height (z : ℂ) := Real.arcosh ((‖z+1‖+‖z-1‖)/2)

theorem focal (z : ℂ) : 1 ≤ (‖z+1‖+‖z-1‖)/2 := by
  have h := norm_sub_le (z+1) (z-1)
  rw [show z+1-(z-1) = 2 by ring, norm_ofNat] at h
  linarith

theorem height_nonneg (z : ℂ) : 0 ≤ height z := Real.arcosh_nonneg (focal z)

@[fun_prop] theorem height_cont : Continuous height :=
  Real.continuousOn_arcosh.comp_continuous (by fun_prop) (fun z => focal z)

theorem height_zero {z : ℂ} (hi : z.im = 0) (hb : ‖z‖ ≤ 1) : height z = 0 := by
  have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hh := (abs_le.mp ((Complex.abs_re_le_norm z).trans hb))
  unfold height
  conv_lhs => rw [← hz, ← ofReal_one, ← ofReal_add, ← ofReal_sub, norm_real, norm_real]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hh.1]),
    abs_of_nonpos (by linarith [hh.2]), show (z.re+1+ -(z.re-1))/2 = 1 by ring]
  simp

theorem height_cosh (z : ℂ) : height (cosh z) = |z.re| := by
  have hp : cosh z + 1 = (exp z + 1)^2 / (2 * exp z) := by
    rw [cosh, exp_neg]
    field_simp [exp_ne_zero]; ring
  have hm : cosh z - 1 = (exp z - 1)^2 / (2 * exp z) := by
    rw [cosh, exp_neg]
    field_simp [exp_ne_zero]; ring
  unfold height
  rw [hp, hm, norm_div, norm_div, norm_pow, norm_pow, ← add_div,
    parallelogram_law_with_norm ℂ, norm_one, norm_mul, norm_ofNat, norm_exp]
  have he : 2 * (Real.exp z.re ^ 2 + (1:ℝ) ^ 2) / (2 * Real.exp z.re) / 2 =
      Real.cosh |z.re| := by
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_neg]
    field_simp
  rw [he, Real.arcosh_cosh (abs_nonneg _)]

def Supports (h : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ (g z).re = h z ∧
    ∀ᶠ w in 𝓝 z, (g w).re ≤ h w

theorem height_support (z : ℂ) : Supports height z := by
  by_cases h : height z = 0
  · exact ⟨fun _ => 0, analyticAt_const, h.symm, Eventually.of_forall height_nonneg⟩
  obtain ⟨a,ha⟩ : ∃ a : ℂ, cosh a = z ∧ 0 ≤ a.re := by
    obtain ⟨u,hu⟩ := Complex.cos_surjective z
    rw [← cosh_mul_I] at hu
    rcases le_total 0 (u*I).re with h'|h'
    · exact ⟨_,hu,h'⟩
    · exact ⟨-(u*I), by rw [cosh_neg, hu], by simpa using h'⟩
  obtain ⟨rfl,ha⟩ := ha
  have hd : deriv cosh a ≠ 0 := by
    rw [Complex.deriv_cosh]
    intro hs
    have ht := cosh_sq_sub_sinh_sq a
    rw [hs, zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
    rcases sq_eq_one_iff.mp ht with h'|h' <;> rw [h'] at h <;>
      exact h (height_zero (by simp) (by simp))
  have hf := Complex.analyticAt_cosh (x := a)
  refine ⟨_, hf.analyticAt_localInverse hd, ?_, ?_⟩
  · rw [(hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds, height_cosh,
      abs_of_nonneg ha]
  · filter_upwards [hf.hasStrictDerivAt.eventually_right_inverse hd] with w hw
    conv_rhs => rw [← hw, height_cosh]
    exact le_abs_self _

theorem exp_height (z : ℂ) : Real.exp (2 * height z) ≤ 4 * (1 + ‖z‖ ^ 2) := by
  let v := (‖z+1‖+‖z-1‖)/2
  have hv : 1 ≤ v := focal z
  have he : Real.exp (height z) ≤ 2*v := by
    rw [height, Real.exp_arcosh (focal z)]
    change v + √(v^2-1) ≤ _
    linarith [(Real.sqrt_le_iff.mpr ⟨show 0 ≤ v by linarith, by linarith⟩ :
      √(v^2-1) ≤ v)]
  rw [two_mul, Real.exp_add, ← sq]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans ?_
  have hp := parallelogram_law_with_norm ℂ z 1
  rw [norm_one] at hp
  unfold v
  nlinarith [sq_nonneg (‖z+1‖-‖z-1‖)]

