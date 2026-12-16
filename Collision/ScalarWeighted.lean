module
public import Collision.ScalarComparison
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

variable {Ω : Type} [Fintype Ω]

theorem weighted_derivative (μ R : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hμ : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i ≤ 1)
    (_hR : ∀ i, 0 ≤ R i) (hf : ∀ i, Differentiable ℂ (f i)) (hf0 : ∀ i, f i 0 = 1)
    (hr : ∀ i, R i ≤ 2 * (deriv (f i) 0).re)
    (hneg : ∀ i (x : ℝ), x ≤ 0 → (f i x).im = 0 ∧ ‖f i x‖ ≤ 1)
    {L b : ℝ} (hL : 2 ≤ L) (hb : 0 < b)
    (growth : ∀ z : ℂ, (∑ i, μ i * ‖f i z‖^2) ≤ Real.exp (2 * (L-1+b*‖z‖))) :
    (∑ i, μ i * R i) ≤ 16*b*L/Real.pi := by
  let a := Real.pi/4
  have ha : 0 < a := by unfold a; positivity
  have hl : 0 < L := by linarith
  let A := L / (a*b)
  have hA : 0 < A := by unfold A; positivity
  let C := b*A/2
  have hc : 0 < C := by unfold C; positivity
  let w : ℂ → ℂ := fun z => ↑A * sin z ^ 2
  let g : ℂ → ℂ := fun z => ↑(L/a) * z + ↑C * sin (2*z)
  have gr (z : ℂ) : (g z).re = L/a * z.re + C * (Real.sin (2*z.re) * Real.cosh (2*z.im)) := by
    simp only [g, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, (sin_parts _).1]
    norm_num [mul_re, mul_im]
  have hw (z : ℂ) (hz : z ∈ strip a) :
      meanH μ f (w z) ≤ L + C * Real.cosh (2*z.im) := by
    have hp' : 0 ≤ b * ‖w z‖ := by positivity
    have h := meanH_bound (f := f) hμ hp (w z) (B := L + b * ‖w z‖) (by linarith)
      (by rw [show L+b*‖w z‖-1 = L-1+b*‖w z‖ by ring]; exact growth _)
    refine h.trans ?_
    unfold w C
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hA, norm_pow, sin_norm]
    have hcos := Real.cos_nonneg_of_mem_Icc (x := 2*z.re)
      ⟨by linarith [hz.1,Real.pi_pos], by linarith [show z.re ≤ Real.pi/4 from hz.2]⟩
    linarith [mul_nonneg (mul_pos hb hA).le hcos]
  have hcmp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a) : meanH μ f (w x) ≤ (g x).re := by
    refine comparison hμ hf hneg ha le_rfl (show 0 < L+C by positivity)
      (fun z _ => by unfold w; fun_prop) (fun z _ => by unfold g; fun_prop) ?_ ?_ ?_ x hx hx'
    · intro z hz
      have hs : 0 ≤ Real.sin (2*z.re) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hz.1]) (by linarith [show z.re ≤ Real.pi/4 from hz.2, Real.pi_pos])
      have hg0 : 0 ≤ (g z).re := by rw [gr]; have := hz.1; positivity
      have he : Real.cosh (2*z.im) ≤ Real.exp (2*|z.im|) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (show 2*z.im ≤ 2*|z.im| by linarith [le_abs_self z.im]),
          Real.exp_le_exp.mpr (show -(2*z.im) ≤ 2*|z.im| by linarith [neg_le_abs z.im])]
      have he' : 1 ≤ Real.exp (2*|z.im|) := Real.one_le_exp_iff.mpr (by positivity)
      linarith [hw z hz, mul_le_mul_of_nonneg_left he hc.le, mul_le_mul_of_nonneg_left he' hl.le]
    · intro z hz hza
      rw [gr, hza, div_mul_cancel₀ _ ha.ne', show 2*a = Real.pi/2 by unfold a; ring,
        Real.sin_pi_div_two, one_mul]
      exact hw z hz
    · intro z _ hz
      have hs : (sin z).re = 0 := by rw [(sin_parts _).1,hz]; simp
      rw [gr, hz]
      simp only [w, sq, mul_re, mul_im, ofReal_re, ofReal_im, hs, mul_zero, zero_mul, add_zero,
        sub_zero, zero_sub, Real.sin_zero, le_refl, and_true]
      exact mul_nonpos_of_nonneg_of_nonpos hA.le (neg_nonpos.mpr (mul_self_nonneg _))
  let W (x : ℝ) := A * Real.sin x ^ 2
  let G (x : ℝ) := L/a*x + C*Real.sin (2*x)
  have hw' : Tendsto (fun x => W x / x^2) (𝓝[>] 0) (𝓝 A) := by
    simpa only [W, one_mul, one_pow, mul_one, div_pow, mul_div_assoc] using
      ((sin_slope 1).pow 2).const_mul A
  have hg' : Tendsto (fun x => G x / x) (𝓝[>] 0) (𝓝 (L/a + C*2)) := by
    refine (((sin_slope 2).const_mul C).const_add (L/a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold G
    have : 0 < x := hx
    field_simp
  have hd := meanH_slope hμ hf hf0 hr hA hw' hg' (by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ha]
      with x hx hx'
    have h := hcmp x (show 0 < x from hx).le hx'.2.le
    rw [gr, ofReal_re, ofReal_im, mul_zero, Real.cosh_zero, mul_one] at h
    have he : w x = ↑(W x) := by simp [w,W]
    rwa [he] at h)
  apply (mul_le_mul_iff_left₀ hA).mp
  refine hd.trans_eq ?_
  unfold C A a
  field_simp
  ring

