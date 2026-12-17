module

public import Collision.CubeRootOptimal
public import Collision.CubeRootPhysicalColumns
import Mathlib.Tactic

/-! # Visible partners on the physical trajectory columns

The mask, visible table and fresh replacement label determine a draw.
One corrected input serves all the partner addresses on that draw.
The information and pinching budgets hold for the same mask law.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix Real Kernel
open scoped BigOperators Classical
noncomputable section

variable {N d k t b T S : ℕ} {r ε : ℝ}

/-- Average over the mask law and two fresh uniform choices. -/
def drawMean (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r) (f : Draw N → ℝ) :=
  ∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, f (ω.2.1, G, y)

theorem drawMean_mono (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)
    {f g : Draw N → ℝ} (h : ∀ z, f z ≤ g z) :
    drawMean μ f ≤ drawMean μ g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _) (μ.weight_nonneg ω)

theorem drawMean_mul (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)
    (c : ℝ) (f : Draw N → ℝ) :
    drawMean μ (fun z => c * f z) = c * drawMean μ f := by
  rw [drawMean, drawMean, Finset.mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_left_comm]
  simp only [mul_expect]

theorem drawMean_add_one [NeZero N] (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)
    (f : Draw N → ℝ) :
    drawMean μ (fun z => f z + 1) = drawMean μ f + 1 := by
  simp only [drawMean, expect_add_distrib, Fintype.expect_const, mul_add, mul_one,
    sum_add_distrib, μ.weight_sum]

private theorem interval_scales (hn : 1 ≤ N) :
    partnerConstant N ≤ intervalFactor N ∧
    8 * (16 * log (2*N)) ≤ intervalFactor N ∧
    4 * (16 * log (2*N)) ≤ intervalFactor N ∧
    partnerConstant N * (48 * log (2*N) + 1) ≤ intervalFactor N := by
  have hK := (partnerConstant_bounds hn).1
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ log (2*N) := log_nonneg (by linarith only [hn'])
  have he : intervalFactor N = 64 * partnerConstant N * (1 + log (2*N)) := by
    unfold intervalFactor partnerConstant logBudget
    ring
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [hK, hl, mul_nonneg (sub_nonneg.mpr hK) hl]

private theorem mean_partner_bounds [NeZero N] (ht : 1 ≤ T)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (info loss f g h : Draw N → ℝ)
    (hi : drawMean μ info ≤ 16 * log (2*N) * ε^6 * T)
    (hl : drawMean μ loss ≤ 48 * log (2*N))
    (hf : ∀ z, T * f z ≤ 8 * info z) (hg : ∀ z, g z ≤ 4 * info z)
    (hh : ∀ z, h z ≤ partnerConstant N * (loss z + 1)) :
    drawMean μ f ≤ intervalFactor N * ε^6 ∧
    drawMean μ g ≤ intervalFactor N * ε^6 * T ∧
    drawMean μ h ≤ intervalFactor N := by
  have hn : 1 ≤ N := NeZero.one_le
  have ht' : 0 < (T : ℝ) := by exact_mod_cast ht
  obtain ⟨_,h₁,h₂,h₃⟩ := interval_scales hn
  have hk : 0 ≤ partnerConstant N := (by norm_num : (0:ℝ) ≤ 8).trans
    (partnerConstant_bounds hn).1
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ ht').mp
    have h₀ := drawMean_mono μ hf
    rw [drawMean_mul, drawMean_mul] at h₀
    apply (h₀.trans (mul_le_mul_of_nonneg_left hi (by norm_num))).trans
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ε^6 * T by positivity)]
  · have h₀ := drawMean_mono μ hg
    rw [drawMean_mul] at h₀
    apply (h₀.trans (mul_le_mul_of_nonneg_left hi (by norm_num))).trans
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ ε^6 * T by positivity)]
  · have h₀ := drawMean_mono μ hh
    rw [drawMean_mul, drawMean_add_one] at h₀
    exact h₀.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hl 1) hk).trans h₃)

set_option maxHeartbeats 1500000 in
/-- Simultaneous changes for the actual columns at a cut. A single
adjusted input works for every address on the same draw. -/
theorem physical_partners [NeZero N]
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)
    (hinit : ∑ j, mass (init j) ≤ 1) (ht : 1 ≤ T)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (hi : (∑ ω, μ.weight ω * infoAt L D init P ω.2.1) ≤ 16 * log (2*N) * ε^6 * T)
    (hl : (∑ ω, μ.weight ω * lossAt L D init P ω.2.1) ≤ 48 * log (2*N)) :
    ∃ (X' : Draw N → Matrix (Row d k b) (PhysicalCol N k t) ℂ)
      (W : Draw N → Fin N → Matrix (Row d k b) (PhysicalCol N k t) ℂ)
      (Z : Draw N → Fin N → Matrix (Row d k b) (Row d k b) ℂ),
    let U := physicalColumns L D init P
    let X := fun z : Draw N => U z.1 z.2.1
    (∀ z, ∃ B, X' z = X z * B) ∧
    (∀ z i, ∃ B, X' z + W z i = changed z (U z.1) i * B) ∧
    (∀ z i, pinch (sectorAt D P z.1) (Z z i) = Z z i) ∧
    (∀ z, LeftCap (Z z) (intervalFactor N * T)) ∧
    drawMean μ (fun z => hs (X z - X' z)) ≤ intervalFactor N * ε^6 ∧
    drawMean μ (fun z => ∑ i, hs (W z i)) ≤ intervalFactor N * ε^6 * T ∧
    drawMean μ (fun z => ∑ i, hs (W z i - Z z i * X z)) ≤ intervalFactor N := by
  let U := physicalColumns L D init P
  let X := fun z : Draw N => U z.1 z.2.1
  have hn : 1 ≤ N := NeZero.one_le
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hu := physicalColumns_purifies L D init P hinit
  have h (z : Draw N) : PartnerFit (sectorAt D P z.1) (X z) (changed z (U z.1)) T
      (partnerConstant N) := by
    obtain ⟨hr,ha⟩ := draw_trace L D init P z (U z.1) (hu z.1)
    exact partners _ _ _ hn (by simp) ht' hr ha
  unfold PartnerFit at h
  choose X' W Z hx hw hp hz hf hg hh using h
  have hcap (z) : LeftCap (Z z) (intervalFactor N * T) := fun x => (hz z x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (interval_scales hn).1 ht'.le)
      (Resolvent.mass_nonneg x))
  refine ⟨X', W, Z, hx, hw, hp, hcap, ?_⟩
  have hgram := fun z : Draw N => draw_gram L D init P z (U z.1) (hu z.1)
  refine mean_partner_bounds ht μ (drawInfo L D init P) (drawLoss L D init P)
    _ _ _ ?_ ?_ ?_ ?_ ?_
  · simpa only [drawMean, drawInfo_mean] using hi
  · simpa only [drawMean, drawLoss_mean] using hl
  · intro z
    rw [← (hgram z).1]
    exact hf z
  · intro z
    rw [← (hgram z).1]
    exact hg z
  · intro z
    rw [← (hgram z).2]
    exact hh z

set_option maxHeartbeats 1000000 in
/-- The three estimates of (lateeq) on an executed XOR interval, with
the same phase basis and the same law of masks for every estimate. -/
theorem xor_physical_partners [NeZero N]
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
    (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b)
    (hx : XorCircuit A.circuit) (hp : IsPrefix A.circuit (L.append D))
    (hb : 1 ≤ b) (hend : t+b ≤ T) (htn : T ≤ N)
    (he : 0 < ε) (he' : ε < 1/2) (hscale : ε^9*T = (S:ℝ) + b) :
    ∃ (P : IntervalBasis D) (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
      (X' : Draw N → Matrix (Row A.dim A.branches b) (PhysicalCol N A.branches t) ℂ)
      (W : Draw N → Fin N → Matrix (Row A.dim A.branches b) (PhysicalCol N A.branches t) ℂ)
      (Z : Draw N → Fin N → Matrix (Row A.dim A.branches b) (Row A.dim A.branches b) ℂ),
    let U := physicalColumns L D A.init P
    let X := fun z : Draw N => U z.1 z.2.1
    (∀ z, ∃ B, X' z = X z * B) ∧
    (∀ z i, ∃ B, X' z + W z i = changed z (U z.1) i * B) ∧
    (∀ z i, pinch (sectorAt D P z.1) (Z z i) = Z z i) ∧
    (∀ z, LeftCap (Z z) (intervalFactor N * T)) ∧
    drawMean μ (fun z => hs (X z - X' z)) ≤ intervalFactor N * ε^6 ∧
    drawMean μ (fun z => ∑ i, hs (W z i)) ≤ intervalFactor N * ε^6 * T ∧
    drawMean μ (fun z => ∑ i, hs (W z i - Z z i * X z)) ≤ intervalFactor N := by
  obtain ⟨P⟩ := xor_interval_basis A hx L D hp
  obtain ⟨μ,hi,hl⟩ := circuit_budget L D A.init P A.space A.init_mass hb hend htn
    he he' hscale
  exact ⟨P,μ,physical_partners L D A.init P A.init_mass (by omega : 1 ≤ T) μ hi hl⟩

end
end Collision.CubeRoot
