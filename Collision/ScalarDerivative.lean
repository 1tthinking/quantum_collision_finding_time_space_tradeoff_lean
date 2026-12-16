module
public import Collision.ScalarWeighted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

variable {Ω : Type} [Fintype Ω]

theorem unweighted_derivative (μ R : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hμ : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i = 1)
    (_hR : ∀ i, 0 ≤ R i) (hf : ∀ i, Differentiable ℂ (f i)) (hf0 : ∀ i, f i 0 = 1)
    (hr : ∀ i, R i ≤ 2 * (deriv (f i) 0).re)
    (hneg : ∀ i (x : ℝ), x ≤ 0 → (f i x).im = 0 ∧ ‖f i x‖ ≤ 1)
    {L b : ℝ} (hL : 2 ≤ L) (hb : 0 < b)
    (growth : ∀ z : ℂ, (∑ i, μ i * ‖f i z‖^2) ≤ Real.exp (2 * (L-1+b*max z.re 0))) :
    (∑ i, μ i * R i) ≤ 8*b*L/Real.pi := by
  have hl : 0 < L := by linarith
  have hi : Tendsto (fun a => 2*b*L/a) (𝓝[<] (Real.pi/4)) (𝓝 (8*b*L/Real.pi)) := by
    rw [show 8*b*L/Real.pi = 2*b*L/(Real.pi/4) by ring]
    exact (continuousAt_const.div continuousAt_id (by positivity : Real.pi/4 ≠ 0)).continuousWithinAt
  apply ge_of_tendsto hi
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < Real.pi/4 by positivity)] with a hav
  obtain ⟨ha,ha'⟩ := hav
  let A := 2*L / (a*b)
  have hA : 0 < A := by unfold A; positivity
  let C := b*(A/4)
  have hc : 0 < C := by unfold C; positivity
  let w : ℂ → ℂ := fun z => ↑(A/4) * ((cos (2*z))⁻¹ - cos (2*z))
  let g : ℂ → ℂ := fun z => ↑(L/a) * z + ↑C * (sin (2*z) / cos (2*z))
  have gr (z : ℂ) : (g z).re = L/a * z.re + C * (sin (2*z) / cos (2*z)).re := by
    simp only [g, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hw (z : ℂ) (hz : z ∈ strip a) :
      meanH μ f (w z) ≤ L + C * (sin (2*z) / cos (2*z)).re := by
    have hp' : 0 ≤ b * max (w z).re 0 := mul_nonneg hb.le (le_max_right _ _)
    have h := meanH_bound (f := f) hμ hp.le (w z) (B := L + b * max (w z).re 0) (by linarith)
      (by rw [show L+b*max (w z).re 0-1 = L-1+b*max (w z).re 0 by ring]; exact growth _)
    refine h.trans (add_le_add_right ?_ _)
    simp only [w, C, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hb.le
    · exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (sec_le_tan ha' hz)) (by positivity)
    · exact mul_nonneg (by positivity) ((le_max_right _ _).trans (sec_le_tan ha' hz))
  have hcmp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a) : meanH μ f (w x) ≤ (g x).re := by
    refine comparison hμ hf hneg ha ha'.le hl ?_ ?_ ?_ ?_ ?_ x hx hx'
    · intro z hz
      unfold w
      have h : AnalyticAt ℂ (fun v => cos (2*v)) z := by fun_prop
      exact analyticAt_const.mul ((h.inv (cos_ne_strip ha' hz)).sub h)
    · intro z hz
      unfold g
      exact AnalyticAt.add (by fun_prop) (analyticAt_const.mul
        (AnalyticAt.div (by fun_prop) (by fun_prop) (cos_ne_strip ha' hz)))
    · intro z hz
      rw [gr]
      have he' : 1 ≤ Real.exp (2*|z.im|) := Real.one_le_exp_iff.mpr (by positivity)
      linarith [hw z hz, mul_le_mul_of_nonneg_left he' hl.le,
        mul_nonneg (div_pos hl ha).le hz.1]
    · intro z hz hza
      rw [gr, hza, div_mul_cancel₀ _ ha.ne']
      exact hw z hz
    · intro z hz he
      have h0 : (2*z).re = 0 := by rw [two_mul,add_re,he,zero_add]
      have h1 := sec_le_tan ha' hz
      rw [tan_real,h0,Real.sin_zero,zero_mul,zero_div] at h1
      have him : (cos (2*z)).im = 0 := by rw [(cos_parts _).2,h0,Real.sin_zero]; ring
      rw [gr, tan_real, h0, he, Real.sin_zero, zero_mul, zero_div]
      refine ⟨?_,?_,by simp⟩
      · simp only [w,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((le_max_left _ _).trans h1)
      · simp [w, mul_im, inv_im, him]
  let W (x : ℝ) := A/4*((Real.cos (2*x))⁻¹ - Real.cos (2*x))
  let G (x : ℝ) := L/a*x + C*(Real.sin (2*x)/Real.cos (2*x))
  have hh : Tendsto (fun x => Real.cos (2*x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((show Continuous (fun x : ℝ => Real.cos (2*x)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  have hw' : Tendsto (fun x => W x / x^2) (𝓝[>] 0) (𝓝 A) := by
    have hh' := (((sin_slope 2).pow 2).div hh one_ne_zero).const_mul (A/4)
    rw [show A / 4 * (2^2 / 1) = A by ring] at hh'
    refine hh'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hh.eventually (lt_mem_nhds zero_lt_one)] with x hx hc'
    have h1 : 0 < x := hx
    have h2 : 0 < Real.cos (2*x) := hc'
    simp only [Pi.div_apply]
    unfold W
    field_simp
    linarith [Real.sin_sq_add_cos_sq (2*x)]
  have hg' : Tendsto (fun x => G x / x) (𝓝[>] 0) (𝓝 (L/a + C*2)) := by
    have hh' := (((sin_slope 2).div hh one_ne_zero).const_mul C).const_add (L/a)
    rw [div_one] at hh'
    refine hh'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Pi.div_apply]
    unfold G
    have : 0 < x := hx
    rw [add_div, mul_div_cancel_right₀ _ this.ne', mul_div_assoc, div_right_comm]
  have hd := meanH_slope hμ hf hf0 hr hA hw' hg' (by
    filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    have h := hcmp x hx.1.le hx.2.le
    have he : w x = ↑(W x) := by simp [w,W]
    have he' : g x = ↑(G x) := by simp [g,G]
    rwa [he,he',ofReal_re] at h)
  apply (mul_le_mul_iff_left₀ hA).mp
  refine hd.trans_eq ?_
  unfold C A
  field_simp
  ring

