module
public import Collision.ScalarHeight
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Collision.Tradeoff
open Complex Filter Topology Finset
open scoped Real

variable {Ω : Type} [Fintype Ω]

def meanH (μ : Ω → ℝ) (f : Ω → ℂ → ℂ) (z : ℂ) :=
  √(∑ i, μ i * height (f i z)^2)

theorem meanH_sq {μ : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i) (f : Ω → ℂ → ℂ) (z : ℂ) :
    meanH μ f z ^ 2 = ∑ i, μ i * height (f i z)^2 :=
  Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _))

theorem meanH_cont (μ : Ω → ℝ) {f : Ω → ℂ → ℂ} (hf : ∀ i, Continuous (f i)) :
    Continuous (meanH μ f) := by unfold meanH; fun_prop

theorem meanH_support {μ : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f : Ω → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (z : ℂ) :
    Supports (meanH μ f) z := by
  by_cases hz : meanH μ f z = 0
  · exact ⟨fun _ => 0, analyticAt_const, hz.symm, Eventually.of_forall fun _ => Real.sqrt_nonneg _⟩
  have hp : 0 < meanH μ f z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  choose g hg hg0 hg' using fun i => height_support (f i z)
  refine ⟨fun w => (∑ i, ((μ i * height (f i z) : ℝ) : ℂ) * g i (f i w)) /
    (meanH μ f z : ℂ), ?_, ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const (ofReal_ne_zero.mpr hz)
    refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
    exact (hg i).comp ((hf i).analyticAt z)
  · rw [div_ofReal_re, re_sum, div_eq_iff hp.ne', ← sq, meanH_sq hμ]
    exact sum_congr rfl fun i _ => by rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hg0]; ring
  have ht : ∀ᶠ w in 𝓝 z, ∀ i, (g i (f i w)).re ≤ height (f i w) :=
    eventually_all.mpr fun i => ((hf i).continuous.tendsto z).eventually (hg' i)
  filter_upwards [ht] with w hw
  rw [div_ofReal_re, re_sum, div_le_iff₀ hp, mul_comm]
  refine le_trans (b := ∑ i, μ i * height (f i z) * height (f i w))
    (sum_le_sum fun i _ => ?_) ?_
  · rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hw i) (mul_nonneg (hμ i) (height_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg hp.le (show 0 ≤ meanH μ f w from Real.sqrt_nonneg _))
  rw [mul_pow, meanH_sq hμ, meanH_sq hμ]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)) (fun i _ => mul_nonneg (hμ i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

theorem square_exp_majorant {x B : ℝ} (hx : 0 ≤ x) (hb : 2 ≤ B) :
    x^2 ≤ B^2 - B + B * Real.exp (2*x) / Real.exp (2*B) := by
  have hb0 : 0 ≤ B := by linarith
  rw [mul_div_assoc, ← Real.exp_sub, ← mul_sub, two_mul, Real.exp_add, ← sq]
  rcases le_total x (B-1) with h|h
  · nlinarith [mul_nonneg hb0 (sq_nonneg (Real.exp (x-B)))]
  have h' := pow_le_pow_left₀ (show 0 ≤ x-B+1 by linarith) (Real.add_one_le_exp (x-B)) 2
  nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) (sq_nonneg (x-B)), mul_le_mul_of_nonneg_left h' hb0]

theorem meanH_bound {μ : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hp : ∑ i, μ i ≤ 1)
    {f : Ω → ℂ → ℂ} (z : ℂ) {B : ℝ} (hb : 2 ≤ B)
    (hg : ∑ i, μ i * ‖f i z‖^2 ≤ Real.exp (2*(B-1))) :
    meanH μ f z ≤ B := by
  have hb0 : 0 ≤ B := by linarith
  have he : 7 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hc : 7 ≤ Real.exp (2*(B-1)) := he.trans (Real.exp_le_exp.mpr (by linarith))
  have h1 : ∑ i, μ i * Real.exp (2 * height (f i z)) ≤ Real.exp (2*B) := by
    calc
      _ ≤ ∑ i, 4*(μ i + μ i * ‖f i z‖^2) := by
        refine sum_le_sum fun i _ => ?_
        convert mul_le_mul_of_nonneg_left (exp_height (f i z)) (hμ i) using 1
        ring
      _ ≤ Real.exp (2*B) := by
        rw [← mul_sum, sum_add_distrib,
          show 2*B = 2 + 2*(B-1) by ring, Real.exp_add]
        nlinarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (2*(B-1))).le]
  apply le_of_sq_le_sq _ hb0
  rw [meanH_sq hμ]
  calc
    _ ≤ ∑ i, (μ i * (B^2 - B) + B * (μ i * Real.exp (2*height (f i z))) / Real.exp (2*B)) := by
      refine sum_le_sum fun i _ => ?_
      convert mul_le_mul_of_nonneg_left (square_exp_majorant (height_nonneg _) hb) (hμ i) using 1
      ring
    _ ≤ B^2 := by
      rw [sum_add_distrib, ← sum_mul, ← sum_div, ← mul_sum]
      have h2 := mul_le_mul_of_nonneg_right hp (show 0 ≤ B^2-B by nlinarith)
      have h3 := (div_le_iff₀ (Real.exp_pos (2*B))).mpr (mul_le_mul_of_nonneg_left h1 hb0)
      linarith

