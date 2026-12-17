module

public import Collision.CubeRootReveal
public import Collision.CubeRootRecordPotential
import Mathlib.Tactic

/-! # Averaged costs of the record fits

The information and its loss are increments of two different potentials.
The first is the conditional entropy of work. The second is the entropy
cost of pinching the work sectors, with the sign reversed.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

open Function Sampling
variable {A V I J K B : Type} [Fintype A] [Fintype V] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype B] [DecidableEq B] {ε : ℝ}

namespace Reveal
variable (R : Reveal A V I J K)

def prob (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V) :=
  (gram (R.Y b z i y)).trace.re / (gram (R.X b z)).trace.re

omit [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem prob_nonneg (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V) :
    0 ≤ R.prob b z i y :=
  div_nonneg (gram_pos _).trace_nonneg.1 (gram_pos _).trace_nonneg.1

omit [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem prob_trace (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V) :
    (gram (R.Y b z i y)).trace.re = R.prob b z i y * (gram (R.X b z)).trace.re := by
  rw [prob]
  by_cases h : (gram (R.X b z)).trace.re = 0
  · rw [h, mul_zero]
    have ht : ∑ j, (gram (R.Y b z i j)).trace.re = 0 := by
      rw [← Complex.re_sum, ← trace_sum, R.total, h]
    exact (sum_eq_zero_iff_of_nonneg
      (fun j _ => (gram_pos (R.Y b z i j)).trace_nonneg.1)).mp ht y (mem_univ y)
  · rw [div_mul_cancel₀ _ h]

def information (b : A → Bool) :=
  ∑ z, ∑ i, recordInformation (R.X b z) (R.Y b z i) (R.prob b z i)

omit [DecidableEq J] [DecidableEq K] in
theorem information_budget (he : 0 < ε) (he' : ε ≤ 1) :
    (∫ θ in (0:ℝ)..ε, mean R.information θ) / ε ≤
      R.potential workPotential (fun _ => false) / ε := by
  have h (b z i) := information_split _ _ _ (R.total b z i)
    (R.prob_nonneg b z i) (R.prob_trace b z i)
  have heq : R.information = R.cost workPotential := by
    funext b
    simp only [information, h, cost]
  rw [heq]
  refine R.average_cost workPotential he he' (workPotential_zero I)
    (fun _ _ => workPotential_nonneg (gram_pos _)) ?_
  intro b z i
  rw [← h]
  exact recordInformation_nonneg _ _ _ (R.total b z i)
    (R.prob_nonneg b z i) (R.prob_trace b z i)

variable (g : I → B)

def loss (b : A → Bool) := ∑ z, ∑ i, recordLoss g (R.X b z) (R.Y b z i)

omit [Fintype A] [DecidableEq J] [DecidableEq K] in
theorem loss_nonneg (b : A → Bool) (z : StringAt A V) (i : A) :
    0 ≤ recordLoss g (R.X b z) (R.Y b z i) := by
  rw [recordLoss, ← relative_pinch_sum (gram_pos _) (fun y => gram_pos (R.Y b z i y))
    (R.total b z i) g]
  refine sum_nonneg fun y _ => ?_
  obtain ⟨M,hM⟩ := right_of_gram_sum _ _ (R.total b z i) y
  rw [hM]
  exact drop_nonneg g _ _ (supported_right _ M) (supported_pinch_right _ M g)

omit [DecidableEq J] [DecidableEq K] in
theorem loss_budget {H : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hu : ∀ b, R.potential (pinchCost g) b ≤ H) :
    (∫ θ in (0:ℝ)..ε, mean (R.loss g) θ) / ε ≤ H / ε := by
  let f := fun P => -pinchCost g P
  have heq : R.loss g = R.cost f := by
    funext b
    simp only [loss, recordLoss, cost, f, sum_neg_distrib, neg_sub_neg]
  have hz : pinchCost g 0 = 0 := by
    have h : pinch g (0 : Matrix I I ℂ) = 0 := by ext; simp [pinch]
    rw [pinchCost,h,sub_self]
  have hc : R.cost f = remaining (R.potential (pinchCost g)) := by
    rw [R.cost_eq f (by simp [f,hz])]
    simp only [potential, f, sum_neg_distrib, neg_neg]
    rfl
  have hb (b) : 0 ≤ R.potential (pinchCost g) b ∧ R.potential (pinchCost g) b ≤ H :=
    ⟨sum_nonneg fun _ _ => entropy_pinch_lower g (gram_pos _), hu b⟩
  rw [heq,hc]
  apply sampleder _ he he' hb
  intro i b
  have h := R.step f (by simp [f,hz]) (update b i false) i
  simp only [update_self, Bool.false_eq_true, ite_false, update_idem, f, potential,
    sum_neg_distrib, neg_sub_neg] at h
  rw [increment,potential,potential,← h]
  exact sum_nonneg fun z _ => R.loss_nonneg g _ z i

end Reveal

end
end Collision.CubeRoot.LocalFit
