module

public import Collision.CubeRootSampleTag
import Mathlib.Tactic

/-! # Forgetting a record after tracing out the work

Flattening the work row into the column index leaves a one-dimensional
state. The information of forgetting then becomes a weighted classical
relative entropy. Null blocks contribute zero on both sides.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix Finset Real
open scoped BigOperators ComplexOrder
noncomputable section

variable {I J K D L : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype D] [Fintype L]

def flattenWork (X : Matrix I J ℂ) : Matrix Unit (I × J) ℂ :=
  Matrix.of fun _ a => X a.1 a.2

theorem hs_flattenWork (X : Matrix I J ℂ) : hs (flattenWork X) = hs X := by
  simp only [hs, mass, Fintype.sum_unique, Fintype.sum_prod_type, flattenWork, Matrix.of_apply]

theorem entropy_one_row (Z : Matrix Unit J ℂ) : entropy (gram Z) = negMulLog (hs Z) := by
  have hp := gram_pos Z
  have hh : hs Z = ∑ i, eigen hp i := (hs_trace Z).trans (trace_eigen hp)
  rw [entropy_spectrum hp.isHermitian, hh, Fintype.sum_unique, Fintype.sum_unique]

theorem entropy_flattenWork (X : Matrix I J ℂ) :
    entropy (gram (flattenWork X)) = negMulLog (hs X) := by
  rw [entropy_one_row, hs_flattenWork]

theorem hs_pool (X : D → Matrix I J ℂ) : hs (pool X) = ∑ d, hs (X d) := by
  simp only [hs, mass, Fintype.sum_prod_type, pool, Matrix.of_apply]
  exact sum_comm

theorem hs_of_gram_sum (X : Matrix I J ℂ) (Y : L → Matrix I K ℂ)
    (hsum : ∑ y, gram (Y y) = gram X) :
    ∑ y, hs (Y y) = hs X := by
  simpa only [hs_trace, gram, Matrix.trace_sum, Complex.re_sum] using
    congrArg (fun A => (Matrix.trace A).re) hsum

theorem hs_div_mul (X : Matrix I J ℂ) (Y : L → Matrix I K ℂ)
    (hsum : ∑ y, gram (Y y) = gram X) (y : L) :
    hs X * (hs (Y y) / hs X) = hs (Y y) := by
  by_cases hz : hs X = 0
  · have h := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      (show 0 ≤ hs (Y j) by unfold hs mass; positivity))).mp
        ((hs_of_gram_sum X Y hsum).trans hz) y (mem_univ y)
    rw [h, zero_div, mul_zero]
  exact mul_div_cancel₀ _ hz

theorem hs_classicalEntropy (X : Matrix I J ℂ) (Y : L → Matrix I K ℂ)
    (hsum : ∑ y, gram (Y y) = gram X) :
    hs X * classicalEntropy (fun y => hs (Y y) / hs X) =
      (∑ y, negMulLog (hs (Y y))) - negMulLog (hs X) := by
  have he (y : L) : hs X * negMulLog (hs (Y y) / hs X) =
      negMulLog (hs (Y y)) + hs (Y y) * log (hs X) := by
    rw [negMulLog, negMulLog, ← mul_assoc, mul_neg, hs_div_mul X Y hsum]
    by_cases hy : hs (Y y) = 0
    · simp [hy]
    have hx : hs X ≠ 0 := by
      intro h
      have he := hs_div_mul X Y hsum y
      rw [h, zero_mul] at he
      exact hy he.symm
    rw [Real.log_div hy hx]
    ring
  rw [classicalEntropy, Finset.mul_sum]
  simp only [he, sum_add_distrib, ← Finset.sum_mul, hs_of_gram_sum X Y hsum]
  rw [negMulLog, neg_mul, sub_neg_eq_add]

variable (X : D → Matrix I J ℂ) (Y : L → D → Matrix I K ℂ)

theorem hs_pool_mix (hsum : ∀ d, ∑ y, gram (Y y d) = gram (X d)) (y : L) :
    ∑ d, hs (X d) * (hs (Y y d) / hs (X d)) =
      (∑ d, hs (X d)) * (hs (pool (Y y)) / hs (pool X)) := by
  rw [← hs_pool, hs_div_mul (pool X) (fun z => pool (Y z)) (pool_gram_sum X Y hsum),
    hs_pool]
  exact sum_congr rfl fun d _ => hs_div_mul (X d) (fun z => Y z d) (hsum d) y

theorem forgetInfo_flattenWork (hsum : ∀ d, ∑ y, gram (Y y d) = gram (X d)) :
    (∑ d, hs (X d) * classicalRelative (fun y => hs (Y y d) / hs (X d))
      (fun y => hs (pool (Y y)) / hs (pool X))) =
      forgetInfo (fun d => flattenWork (X d)) (fun y d => flattenWork (Y y d)) := by
  have hm := classical_information_weighted (fun d => hs (X d))
    (fun d y => hs (Y y d) / hs (X d)) (fun y => hs (pool (Y y)) / hs (pool X))
    (hs_pool_mix X Y hsum)
  rw [hm, ← hs_pool, hs_classicalEntropy (pool X) (fun y => pool (Y y))
    (pool_gram_sum X Y hsum)]
  have he d := hs_classicalEntropy (X d) (fun z => Y z d) (hsum d)
  simp only [he, forgetInfo, entropy_one_row, hs_pool, hs_flattenWork, sum_sub_distrib]
  ring

end
end Collision.CubeRoot.LocalFit
