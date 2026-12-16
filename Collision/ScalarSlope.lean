module
public import Collision.ScalarStrip
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

theorem log_height (z : ℂ) (hz : 0 < z.re) : 2 * Real.log z.re ≤ height z ^ 2 := by
  have h : z.re ≤ Real.cosh (height z) := by
    rw [height, Real.cosh_arcosh (focal z)]
    have ha := re_le_norm (z+1)
    have hb := re_le_norm (z-1)
    rw [add_re,one_re] at ha
    rw [sub_re,one_re] at hb
    linarith
  linarith [(Real.log_le_iff_le_exp hz).mpr (h.trans (Real.cosh_le_exp_half_sq _))]

theorem slope_zero {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (h0 : f 0 = 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 d) := by
  simpa only [smul_eq_mul, zero_add, h0, sub_zero, div_eq_inv_mul] using
    h.tendsto_slope_zero_right

theorem sin_slope (k : ℝ) :
    Tendsto (fun x => Real.sin (k*x) / x) (𝓝[>] 0) (𝓝 k) := by
  apply slope_zero (by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul k).sin)
  simp

variable {Ω : Type} [Fintype Ω] {μ R : Ω → ℝ} {f : Ω → ℂ → ℂ}

theorem meanH_zero (μ : Ω → ℝ)
    (hneg : ∀ i (x : ℝ), x ≤ 0 → (f i x).im = 0 ∧ ‖f i x‖ ≤ 1)
    {w : ℂ} (hw : w.re ≤ 0) (hw' : w.im = 0) : meanH μ f w = 0 := by
  have he : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hw']
  have hz (i : Ω) : height (f i w) = 0 := by
    have hi := hneg i w.re hw
    rw [he] at hi
    exact height_zero hi.1 hi.2
  simp [meanH, hz]

theorem meanH_slope (hμ : ∀ i, 0 ≤ μ i)
    (hf : ∀ i, Differentiable ℂ (f i)) (hf0 : ∀ i, f i 0 = 1)
    (hr : ∀ i, R i ≤ 2 * (deriv (f i) 0).re)
    {w g : ℝ → ℝ} {A D : ℝ} (hA : 0 < A)
    (hw : Tendsto (fun x => w x / x^2) (𝓝[>] 0) (𝓝 A))
    (hg : Tendsto (fun x => g x / x) (𝓝[>] 0) (𝓝 D))
    (hle : ∀ᶠ x in 𝓝[>] (0:ℝ), meanH μ f (w x) ≤ g x) :
    (∑ i, μ i * R i) * A ≤ D^2 := by
  let F := fun x : ℝ => ∑ i, μ i * (2 * Real.log (f i x).re)
  let d := ∑ i, μ i * (2 * (deriv (f i) 0).re)
  have hF : HasDerivAt F d 0 := by
    unfold F d
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h : HasDerivAt (f i) (deriv (f i) 0) (↑(0:ℝ) : ℂ) := by
      rw [ofReal_zero]; exact (hf i 0).hasDerivAt
    simpa [hf0] using ((h.real_of_complex.log (by simp [hf0])).const_mul 2).const_mul (μ i)
  have hF0 : F 0 = 0 := by simp [F,hf0]
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < w x := by
    filter_upwards [hw.eventually (lt_mem_nhds hA), self_mem_nhdsWithin] with x hx hx'
    exact (div_pos_iff_of_pos_right (pow_pos (show 0 < x from hx') 2)).mp hx
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
    have haux := hw.mul ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).pow 2)
    simp only [id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at haux
    refine haux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < x from hx).ne')
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 0 < (f i ↑(w x)).re := by
    apply eventually_all.mpr
    intro i
    have h : Continuous (fun y : ℝ => (f i ↑y).re) := continuous_re.comp
      ((hf i).continuous.comp continuous_ofReal)
    exact ((h.tendsto 0).comp (hw0.mono_right nhdsWithin_le_nhds)).eventually
      (lt_mem_nhds (by simp [hf0]))
  refine le_trans (b := d*A) (mul_le_mul_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hμ i)) hA.le) ?_
  refine le_of_tendsto_of_tendsto (((slope_zero hF hF0).comp hw0).mul hw) (hg.pow 2) ?_
  filter_upwards [hp,hle,hl] with x hx hx' hpos
  change F (w x) / w x * (w x / x^2) ≤ (g x / x)^2
  rw [← mul_div_assoc, div_mul_cancel₀ _ hx.ne', div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (b := meanH μ f (w x)^2) ?_
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 2)
  rw [meanH_sq hμ]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_height _ (hpos i)) (hμ i)

