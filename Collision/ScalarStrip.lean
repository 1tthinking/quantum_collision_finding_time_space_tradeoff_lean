module
public import Collision.ScalarMean
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

theorem Supports.sub {h : ℂ → ℝ} {z : ℂ} (hh : Supports h z) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) : Supports (fun w => h w - (g w).re) z := by
  obtain ⟨u,hu,he,hle⟩ := hh
  exact ⟨fun w => u w - g w, hu.sub hg, by simp [he],
    hle.mono fun w hw => by simp only [sub_re]; gcongr⟩

theorem Supports.comp {h : ℂ → ℝ} {z : ℂ} {g : ℂ → ℂ}
    (hh : Supports h (g z)) (hg : AnalyticAt ℂ g z) : Supports (h ∘ g) z := by
  obtain ⟨u,hu,he,hle⟩ := hh
  exact ⟨u ∘ g, hu.comp hg, he, hg.continuousAt.eventually hle⟩

theorem support_max {K : Set ℂ} (hK : IsCompact K) {h : ℂ → ℝ} (hh : ContinuousOn h K)
    (hs : ∀ z ∈ K, 0 < h z → K ∈ 𝓝 z ∧ Supports h z) (u : ℂ) (hu : u ∈ K) :
    h u ≤ 0 := by
  by_contra! hpos
  obtain ⟨v,hv,hm⟩ := hK.exists_isMaxOn ⟨u,hu⟩ hh
  have hk : IsCompact (K ∩ h ⁻¹' Set.Ici (h v)) :=
    hK.of_isClosed_subset (hh.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) Set.inter_subset_left
  obtain ⟨z,⟨hz,hz'⟩,hmz⟩ := hk.exists_isMaxOn ⟨v,hv,le_rfl⟩ continuous_re.continuousOn
  change h v ≤ h z at hz'
  obtain ⟨hn,g,hg,he,hl⟩ := hs z hz ((hpos.trans_le (hm hu)).trans_le hz')
  have hm' : IsLocalMax (norm ∘ (fun w => exp (g w))) z := by
    filter_upwards [hn,hl] with w hw hgw
    simp only [Function.comp_apply, norm_exp, Real.exp_le_exp, he]
    exact hgw.trans ((hm hw).trans hz')
  have he' := Complex.norm_eventually_eq_of_isLocalMax
    (f := fun w => exp (g w)) (hg.eventually_analyticAt.mono fun w hw =>
      (hw.differentiableAt.cexp)) hm'
  have hev : ∀ᶠ w in 𝓝 z, w.re ≤ z.re := by
    filter_upwards [hn,hl,he'] with w hw hgw heq
    rw [norm_exp, norm_exp, Real.exp_eq_exp, he] at heq
    exact hmz (show w ∈ K ∩ h ⁻¹' Set.Ici (h v) from ⟨hw,hz'.trans (heq ▸ hgw)⟩)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hle := hball (y := z + (↑(ε/2) : ℂ)) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)
  simp only [add_re, ofReal_re] at hle
  linarith

theorem cos_parts (z : ℂ) :
    (cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  have h : cos z = ↑(Real.cos z.re * Real.cosh z.im) - ↑(Real.sin z.re * Real.sinh z.im) * I := by
    conv_lhs => rw [← re_add_im z, cos_add_mul_I]
    simp
  rw [h]; simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im]; simp

theorem sin_parts (z : ℂ) :
    (sin z).re = Real.sin z.re * Real.cosh z.im ∧
    (sin z).im = Real.cos z.re * Real.sinh z.im := by
  have h : sin z = ↑(Real.sin z.re * Real.cosh z.im) + ↑(Real.cos z.re * Real.sinh z.im) * I := by
    conv_lhs => rw [← re_add_im z, sin_add_mul_I]
    simp
  rw [h]; simp only [add_re, add_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im]; simp


def strip (a : ℝ) := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ a}

theorem strip_max {h : ℂ → ℝ} {a M : ℝ} (ha : 0 < a) (ha' : a ≤ Real.pi/4)
    (hm : 0 < M) (hh : ContinuousOn h (strip a))
    (hs : ∀ z ∈ strip a, Supports h z)
    (hg : ∀ z ∈ strip a, h z ≤ M * Real.exp (2*|z.im|))
    (he : ∀ z ∈ strip a, z.re = 0 ∨ z.re = a → h z ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ a) : h x ≤ 0 := by
  by_contra! ht
  let ε := h x / 2
  have hε : 0 < ε := by unfold ε; positivity
  let c := Real.cos (3*a/2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let R := 2*M/(ε*c)
  have hr : 0 < R := by unfold R; positivity
  let g : ℂ → ℂ := fun z => ε * cos (3*(z-↑(a/2)))
  have gr (z : ℂ) : (g z).re = ε * (Real.cos (3*(z.re-a/2)) * Real.cosh (3*z.im)) := by
    simp only [g, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, (cos_parts _).1]
    norm_num [mul_re, mul_im]
  have gl (z : ℂ) (hz : z ∈ strip a) : ε * (c * Real.cosh (3*z.im)) ≤ (g z).re := by
    rw [gr]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le) hε.le
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  let K := Set.Icc (0:ℝ) a ×ℂ Set.Icc (-R) R
  have hk : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hk' : K ⊆ strip a := fun _ hw => hw.1
  have hc' : ContinuousOn (fun z => h z - (g z).re) K :=
    (hh.mono hk').sub (by unfold g; fun_prop)
  have hmax := support_max hk hc' (u := ↑x) (hu := by
    exact ⟨⟨hx,hx'⟩, by simp [hr.le]⟩)
  have hres : h x - (g x).re ≤ 0 := by
    apply hmax
    intro z hz hp
    have hneg : 0 < h z := by
      have hpos : 0 < ε * (c * Real.cosh (3*z.im)) := by positivity
      linarith [gl z (hk' hz)]
    have hi : |z.im| < R := by
      by_contra! h'
      have hy : |z.im| = R := le_antisymm (abs_le.mpr hz.2) h'
      have he1 : 2*M ≤ ε*c * Real.exp R := by
        apply (div_le_iff₀' (by positivity : 0 < ε*c)).mp
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R)
      have he2 : Real.exp R * Real.exp (2*R) ≤ 2 * Real.cosh (3*z.im) := by
        rw [← Real.exp_add, show R+2*R = 3*R by ring, ← Real.cosh_abs, abs_mul,
          abs_of_pos (by norm_num : (0:ℝ)<3), hy, Real.cosh_eq]
        linarith [Real.exp_pos (-(3*R))]
      have hg' := hg z (hk' hz)
      rw [hy] at hg'
      linarith [gl z (hk' hz), mul_le_mul_of_nonneg_right he1 (Real.exp_pos (2*R)).le,
         mul_le_mul_of_nonneg_left he2 (show 0 ≤ ε*c by positivity)]
    have h0 : 0 < z.re := lt_of_le_of_ne hz.1.1 fun h' => (he z (hk' hz) (.inl h'.symm)).not_gt hneg
    have ha0 : z.re < a := lt_of_le_of_ne hz.1.2 fun h' => (he z (hk' hz) (.inr h')).not_gt hneg
    refine ⟨?_, (hs z (hk' hz)).sub (g := g) ?_⟩
    · exact inter_mem (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds h0 ha0))
        (continuous_im.continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (abs_lt.mp hi).1 (abs_lt.mp hi).2))
    · unfold g; fun_prop
  rw [gr, ofReal_im, mul_zero, Real.cosh_zero, mul_one] at hres
  linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (3*((x:ℂ).re-a/2))) hε.le,
    show ε = h x / 2 from rfl]

