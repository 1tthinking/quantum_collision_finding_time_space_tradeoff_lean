module
public import Collision.ScalarSlope
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

theorem sin_norm (z : ℂ) : ‖sin z‖^2 = (Real.cosh (2*z.im) - Real.cos (2*z.re))/2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, (sin_parts _).1, (sin_parts _).2,
    Real.cos_two_mul, Real.cosh_two_mul]
  linear_combination (Real.sinh z.im ^ 2 + 1) * Real.sin_sq_add_cos_sq z.re +
    (Real.sin z.re ^ 2 - 1/2) * Real.cosh_sq_sub_sinh_sq z.im

theorem cos_norm (z : ℂ) : normSq (cos z) = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [normSq_apply, (cos_parts _).1, (cos_parts _).2]
  linear_combination (Real.sinh z.im ^ 2) * Real.sin_sq_add_cos_sq z.re +
    (Real.cos z.re ^ 2) * Real.cosh_sq_sub_sinh_sq z.im

theorem tan_real (z : ℂ) :
    (sin z / cos z).re = Real.sin z.re * Real.cos z.re / normSq (cos z) := by
  rw [div_re, ← add_div, (cos_parts _).1, (cos_parts _).2, (sin_parts _).1, (sin_parts _).2]
  congr 1
  linear_combination (Real.sin z.re * Real.cos z.re) * Real.cosh_sq_sub_sinh_sq z.im

theorem cos_pos_strip {a : ℝ} (ha : a < Real.pi/4) {z : ℂ} (hz : z ∈ strip a) :
    0 < Real.cos (2*z).re := by
  rw [two_mul, add_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1,hz.2],by linarith [hz.2]⟩

theorem cos_ne_strip {a : ℝ} (ha : a < Real.pi/4) {z : ℂ} (hz : z ∈ strip a) :
    cos (2*z) ≠ 0 := by
  have h : 0 < (cos (2*z)).re := by
    rw [(cos_parts _).1]
    exact mul_pos (cos_pos_strip ha hz) (Real.cosh_pos _)
  exact ne_of_apply_ne re (by simpa using h.ne')

theorem sec_le_tan {a : ℝ} (ha : a < Real.pi/4) {z : ℂ} (hz : z ∈ strip a) :
    max ((cos (2*z))⁻¹ - cos (2*z)).re 0 ≤ (sin (2*z) / cos (2*z)).re := by
  have hc := cos_pos_strip ha hz
  have hs : 0 ≤ Real.sin (2*z).re := Real.sin_nonneg_of_nonneg_of_le_pi
    (by rw [two_mul, add_re]; linarith [hz.1]) (by rw [two_mul, add_re]; linarith [hz.2, hz.1])
  have hn := Complex.normSq_pos.mpr (cos_ne_strip ha hz)
  rw [tan_real, sub_re, inv_re, (cos_parts _).1]
  refine max_le ?_ (by positivity)
  rw [div_sub' hn.ne', div_le_div_iff_of_pos_right hn, cos_norm]
  generalize (2*z).re = x at *
  generalize (2*z).im = y
  have ht : Real.cosh y * (Real.sin x ^ 2 - Real.sinh y ^ 2) ≤ Real.sin x := by
    have hc1 := Real.one_le_cosh y
    have hs1 := Real.sin_le_one x
    have h1 : Real.sin x ^ 2 ≤ Real.sin x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans hs1) (sub_nonneg.mpr hc1),
      Real.cosh_sq_sub_sinh_sq y, mul_le_mul_of_nonneg_right hc1 (sq_nonneg (Real.sinh y))]
  linarith only [mul_le_mul_of_nonneg_left ht hc.le,
    congrArg (fun v => Real.cos x * Real.cosh y * v) (Real.sin_sq_add_cos_sq x)]

theorem comparison {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {f : Ω → ℂ → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, Differentiable ℂ (f i))
    (hneg : ∀ i (x : ℝ), x ≤ 0 → (f i x).im = 0 ∧ ‖f i x‖ ≤ 1)
    {w g : ℂ → ℂ} {a L : ℝ} (ha : 0 < a) (ha' : a ≤ Real.pi/4)
    (hL : 0 < L)
    (hw : ∀ z ∈ strip a, AnalyticAt ℂ w z)
    (hg : ∀ z ∈ strip a, AnalyticAt ℂ g z)
    (hb : ∀ z ∈ strip a, meanH μ f (w z) ≤ (g z).re + L * Real.exp (2*|z.im|))
    (hr : ∀ z ∈ strip a, z.re = a → meanH μ f (w z) ≤ (g z).re)
    (hl : ∀ z ∈ strip a, z.re = 0 → (w z).re ≤ 0 ∧ (w z).im = 0 ∧ 0 ≤ (g z).re)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a) : meanH μ f (w x) ≤ (g x).re := by
  have hcont := meanH_cont μ (fun i => (hf i).continuous)
  apply sub_nonpos.mp
  refine strip_max (h := fun z => meanH μ f (w z) - (g z).re) ha ha' hL ?_ ?_ ?_ ?_ x hx hx'
  · exact fun z hz => ((hcont.continuousAt.comp (hw z hz).continuousAt).sub
      (continuous_re.continuousAt.comp (hg z hz).continuousAt)).continuousWithinAt
  · exact fun z hz => ((meanH_support hμ hf (w z)).comp (hw z hz)).sub (hg z hz)
  · intro z hz
    linarith [hb z hz]
  · rintro z hz (he|he)
    · obtain ⟨hw1,hw2,hg1⟩ := hl z hz he
      rw [meanH_zero μ hneg hw1 hw2]
      linarith
    · exact sub_nonpos.mpr (hr z hz he)
