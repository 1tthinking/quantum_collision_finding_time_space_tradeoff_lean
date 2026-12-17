module

public import Collision.CubeRootDecodingCost
public import Collision.CubeRootSampleLaw
public import Collision.CubeRootEarly
import Mathlib.Tactic

/-! # From deterministic decoding to the early inequalities

The sample is integrated once, for both errors. The estimates of the
record and tag charges are proved for the full trajectory of the
circuit, including every instrument inside the interval.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Real Matrix LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {N d k t b S T : ℕ} {ε : ℝ}
    {L : Block N d k t} {D : Block N d k b} {init : Fin k → Fin d → ℂ} {P : IntervalBasis D}

private theorem charge_bound (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (he : 0 < ε) (he' : ε ≤ 1)
    (f : Draw N → (Fin N → Bool) → ℝ)
    (g : (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (h : ∀ F U, (𝔼 G, 𝔼 y, f (F,G,y) U) ≤ 2 * g F U) :
    drawMean μ (fun z => ∑ U, sampleWeight ε U * f z U) ≤
      2 * sampleCost ε (fun U => mean (fun F => g F U) (μ.rate 0)) := by
  rw [drawMean_sample, ← sampleCost_mul]
  apply sampleCost_le he he'
  intro U
  unfold mean
  rw [Finset.mul_sum]
  refine sum_le_sum fun F _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h F U)
    (weight_nonneg (μ.pos.le.trans (μ.lower _)) ((μ.upper _).trans (by linarith [μ.small])) _)

set_option maxHeartbeats 1200000 in
theorem Decodes.early (dec : Decodes L D init P ε T) (hn : 2 ≤ N) (k₀ : Fin k)
    (hi : ∑ j, mass (init j) ≤ 1) (hd : d ≤ 2^S) (ht : t+b ≤ T)
    (hb : 1 ≤ b) (htn : T ≤ N) (he : 0 < ε) (he' : ε < 1/2)
    (hscale : ε^9*T = (S:ℝ)+b) (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3)) :
    Nonempty (Early L D init P μ T (intervalFactor N)) := by
  let : NeZero N := ⟨by omega⟩
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hl : 0 ≤ log (2*N) := log_nonneg (by linarith)
  have he1 : ε ≤ 1 := by linarith
  have hr : 1/(N:ℝ) ≤ μ.rate 0 := (rate_lower hb htn he he' hscale).trans (μ.lower 0)
  have hr' : μ.rate 0 ≤ 1 := (μ.upper _).trans (by linarith [μ.small])
  have hr0 : 0 ≤ μ.rate 0 := μ.pos.le.trans (μ.lower _)
  obtain ⟨hH,hlog⟩ := factor_large hn
  unfold Decodes at dec
  choose R hj hs' hfit htag using dec
  let Q (z : Draw N) (U : Fin N → Bool) := R z.1 U z.2.1 z.2.2
  refine early_choice L D init P μ T (intervalFactor N) (by linarith)
    (fun _ => sampleWeight ε) Q (fun _ => sampleWeight_nonneg he he1)
    (fun _ => sampleWeight_sum (Fin N) he) ?_ ?_ ?_ ?_
  · intro z U x
    apply (hj z.1 U z.2.1 z.2.2 x).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH (sq_nonneg _)) (by positivity)) (Resolvent.mass_nonneg _)
  · intro z U i x
    apply (hs' z.1 U z.2.1 z.2.2 i x).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg _))
      (Resolvent.mass_nonneg _)
  · apply (charge_bound μ he he1 (fun z U => ∑ i,
      hs (plainTarget L D init P z i - plainX L D init P z * Q z U i))
      (recordCharge L D init P ε T) hfit).trans
    simp_rw [mean_charge]
    have hf := Records.trajectory_record_budget L D init P k₀ hi hd ht hb he he'.le hscale
      (rfl : ε^3*T = ε^3*T) hr0 (μ.upper 0)
    apply (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc, mul_assoc (intervalFactor N)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hlog]) (by positivity)
  · apply (charge_bound μ he he1 (fun z U => ∑ i,
      hs (Projectors.P (plainSector D P z) readAddr (plainWrong D P z) i
        (plainX L D init P z * Q z U i))) (tagCharge L D init P ε T) htag).trans
    have hh := Records.trajectory_sign_budget L D init P (ε⁻¹^2) (ε^3*T) k₀ hi
      (by omega) he he1 hr hr'
    apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ he.le
    have h₁ := mul_le_mul_of_nonneg_right (μ.upper 0) hl
    have h₂ := mul_le_mul_of_nonneg_right hlog μ.pos.le
    linarith only [h₁, h₂, mul_nonneg hl μ.pos.le]

end
end Collision.CubeRoot.Physical
