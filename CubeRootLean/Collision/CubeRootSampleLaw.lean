module

public import Collision.CubeRootPhysicalPartners
public import Collision.CubeRootSampleBudget
import Mathlib.Tactic

/-! # Finite law of the additional sample

Averaging the probability of each subset over the density interval
gives a finite probability law. It can be sampled independently of
the physical draw, before or after averaging over the mask.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset MeasureTheory Sampling
open scoped BigOperators
noncomputable section

namespace LocalFit

variable {A : Type} [Fintype A] {ε : ℝ}

/-- Probability of one particular subset after averaging over the bias. -/
def sampleWeight (ε : ℝ) (b : A → Bool) : ℝ :=
  (∫ θ in (0:ℝ)..ε, weight θ b) / ε

theorem sampleWeight_nonneg (he : 0 < ε) (he' : ε ≤ 1) (b : A → Bool) :
    0 ≤ sampleWeight ε b :=
  div_nonneg (intervalIntegral.integral_nonneg he.le
    (fun _ ht => weight_nonneg ht.1 (ht.2.trans he') b)) he.le

theorem sampleWeight_cost [DecidableEq A] (ε : ℝ) (f : (A → Bool) → ℝ) :
    (∑ b, sampleWeight ε b * f b) = sampleCost ε f := by
  have hc (b : A → Bool) : Continuous (fun θ => weight θ b) := by
    unfold weight
    apply continuous_finsetProd
    intro i _
    cases b i <;> simp <;> fun_prop
  have hi (b : A → Bool) (_ : b ∈ univ) :
      IntervalIntegrable (fun θ => weight θ b * f b) volume 0 ε :=
    ((hc b).mul continuous_const).intervalIntegrable _ _
  simp only [sampleWeight, sampleCost, mean, intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_mul_const, sum_div, div_mul_eq_mul_div]

theorem sampleWeight_sum (A : Type) [Fintype A] [DecidableEq A] (he : 0 < ε) :
    (∑ b : A → Bool, sampleWeight ε b) = 1 := by
  simpa only [sampleCost, mean, mul_one, weight_sum, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, div_self he.ne'] using
    sampleWeight_cost ε (fun _ : A → Bool => (1:ℝ))

end LocalFit

open LocalFit

variable {N : ℕ} {r : ℝ}

/-- A single mask rate reduces the joint average to a sample cost of
the ordinary product-mask mean. -/
theorem drawMean_sample (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r) (ε : ℝ)
    (f : Draw N → (Fin N → Bool) → ℝ) :
    drawMean μ (fun z => ∑ U, sampleWeight ε U * f z U) =
      sampleCost ε (fun U => mean (fun F => 𝔼 G, 𝔼 y, f (F,G,y) U) (μ.rate 0)) := by
  have hm : μ.mix 0 = 1 := by simpa only [Fin.sum_univ_one] using μ.mix_sum
  rw [← sampleWeight_cost]
  simp only [drawMean, expect_sum_comm, ← mul_expect, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  simp_rw [mul_left_comm (μ.weight _) (sampleWeight ε U), ← mul_sum]
  congr 1
  simpa only [Fin.sum_univ_one, hm, one_mul] using
    mask_mean (fun F => 𝔼 G, 𝔼 y, f (F,G,y) U) μ

end
end Collision.CubeRoot
