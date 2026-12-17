module

public import Collision.CubeRootKernelPositive
public import Collision.CubeRootKernelCompact
public import Collision.CubeRootKernelContinuity
public import Collision.CubeRootKernelTransfer
public import Collision.CubeRootAverage
import Mathlib.Tactic

/-! # One common correction for arbitrary normalized messages

The maps acting on roots are uniformly bounded. After adding the same
amount of uniform noise, compactness yields one convergent subsequence
for every map. The three estimates are closed under this limit.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Filter Topology LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B κ L W : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype κ] [Fintype L] [Fintype W]
    {R : Matrix I I ℂ} {A : κ → Matrix I I ℂ}
    (s : I → B) {n : ℕ} {T H : ℝ}

set_option maxHeartbeats 1000000 in
theorem costs_limit (hR : R.PosSemidef) (hA : ∀ k, (A k).PosSemidef)
    {t : ℕ → ℝ} {q : ℕ → Corrections κ I} {p : Corrections κ I}
    (ht : Tendsto t atTop (𝓝[>] 0)) (hq : Tendsto q atTop (𝓝 p))
    (h : ∀ j, Costs s (smooth (t j) R) (fun k => smooth (t j) (A k)) T H
      (q j).1 (q j).2.1 (q j).2.2) : Costs s R A T H p.1 p.2.1 p.2.2 := by
  have hC := (sqrt_smooth_tendsto hR).comp ht
  have hX := hC.mul hq.fst_nhds
  have hW (k) := ((sqrt_smooth_tendsto (hA k)).comp ht).mul
    (tendsto_pi_nhds.mp hq.snd_nhds.fst_nhds k)
  have hi := tendsto_finsetSum (univ : Finset κ) fun k _ =>
    (coinInfo_smooth_tendsto hR (hA k)).comp ht
  have hl := tendsto_finsetSum (univ : Finset κ) fun k _ =>
    (coinLoss_smooth_tendsto s hR (hA k)).comp ht
  have hh {f : ℕ → Matrix I I ℂ} {P : Matrix I I ℂ} (hf : Tendsto f atTop (𝓝 P)) :
      Tendsto (fun j => hs (f j)) atTop (𝓝 (hs P)) :=
    (continuous_hs.tendsto P).comp hf
  refine ⟨?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hh (hC.sub hX)))
      (tendsto_const_nhds.mul hi) (fun j => (h j).1)
  · exact le_of_tendsto_of_tendsto'
      (tendsto_finsetSum univ fun k _ => hh ((hW k).sub hX))
      (tendsto_const_nhds.mul hi) (fun j => (h j).2.1)
  · exact le_of_tendsto_of_tendsto'
      (tendsto_finsetSum univ fun k _ => hh (((hW k).sub hX).sub
        ((tendsto_pi_nhds.mp hq.snd_nhds.snd_nhds k).mul hC)))
      (tendsto_const_nhds.mul (hl.add tendsto_const_nhds)) (fun j => (h j).2.2)

/-- Singular states require no lower eigenvalue assumption. -/
theorem psd_partners (hn : 1 ≤ n) (hk : Fintype.card κ ≤ n) (ht : 0 < T)
    (hR : R.PosSemidef) (hA : ∀ k, (A k).PosSemidef) (hr : R.trace = 1)
    (ha : ∀ k, (A k).trace = 1) :
    ∃ p : Corrections κ I, Caps s (partnerConstant n * T) p ∧
      Costs s R A T (partnerConstant n) p.1 p.2.1 p.2.2 := by
  let f := fun (t : ℝ) (p : Corrections κ I) =>
    Costs s (smooth t R) (fun k => smooth t (A k)) T (partnerConstant n) p.1 p.2.1 p.2.2
  have hc : 0 ≤ partnerConstant n * T := mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 8).trans (partnerConstant_bounds hn).1) ht.le
  have he (t) (h : t ∈ Set.Ioo (0:ℝ) 1) : ∃ p, Caps s (partnerConstant n * T) p ∧ f t p := by
    obtain ⟨D,J,Z,hd,hj,hz,hcap,hw⟩ := pd_partners s hn hk ht
      (smooth_pd hR hr h.1 h.2)
      (A := fun k => smooth t (A k)) (fun k => smooth_pd (hA k) (ha k) h.1 h.2)
      (smooth_trace t hr) (fun k => smooth_trace t (ha k))
    exact ⟨(D,J,Z),⟨hd,hj,hz,hcap⟩,hw⟩
  have hl (t : ℕ → ℝ) (q : ℕ → Corrections κ I) (p : Corrections κ I)
      (ht' : ∀ j, t j ∈ Set.Ioo (0:ℝ) 1) (ht0 : Tendsto t atTop (𝓝 0))
      (hq : Tendsto q atTop (𝓝 p)) (_ : ∀ j, Caps s (partnerConstant n * T) (q j))
      (_ : Caps s (partnerConstant n * T) p) (hw : ∀ j, f (t j) (q j)) : f 0 p := by
    have ht'' : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall (fun j => (ht' j).1)⟩
    simpa only [f, smooth_zero] using costs_limit s hR hA ht'' hq hw
  simpa only [f, smooth_zero] using exists_caps_zero s hc f he hl

/-- Simultaneous partner lemma for rectangular messages, with independent
column dimensions and an explicit fourth power of 1 + log (2n). -/
theorem partners (X : Matrix I L ℂ) (Y : κ → Matrix I W ℂ)
    (hn : 1 ≤ n) (hk : Fintype.card κ ≤ n) (ht : 0 < T)
    (hr : (X * Xᴴ).trace = 1) (ha : ∀ k, (Y k * (Y k)ᴴ).trace = 1) :
    PartnerFit s X Y T (partnerConstant n) := by
  obtain ⟨⟨D,J,Z⟩,⟨_,_,hz,hcap⟩,hi,hm,he⟩ := psd_partners s hn hk ht
    (posSemidef_self_mul_conjTranspose X) (A := fun k => Y k * (Y k)ᴴ)
    (fun k => posSemidef_self_mul_conjTranspose (Y k)) hr ha
  exact transfer s X Y D J Z ht hz hcap hi hm he

end
end Collision.CubeRoot.Kernel
