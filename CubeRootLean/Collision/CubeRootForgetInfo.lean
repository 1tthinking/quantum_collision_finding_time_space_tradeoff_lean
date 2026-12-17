module

public import Collision.CubeRootAverageForget
public import Collision.CubeRootEnsembleRelative
import Mathlib.Tactic

/-! # Information cost of forgetting one classical record

For outcome `y` the scale is common to all values of the record `d`.
Pooling the columns forgets this record. Summing over outcomes cancels
the relative-entropy trace corrections, leaving conditional mutual
information with the original, possibly unnormalized, weights.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K D L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D] [Fintype L]
    [DecidableEq I]

/-- The range of every positive summand lies in the range of the total.
The right factor is constructed by inverting the total on its support. -/
theorem right_of_gram_sum (X : Matrix I J ℂ) (Y : L → Matrix I K ℂ)
    (hsum : ∑ y, gram (Y y) = gram X) (y : L) :
    ∃ R : Matrix J K ℂ, Y y = X * R := by
  obtain ⟨W, _, _, hinv⟩ := support_inverse (gram_pos X).isHermitian.eq
  let A := gram X * W - 1
  have ha : A * gram X = 0 := by
    unfold A
    rw [Matrix.sub_mul, Matrix.one_mul, hinv, sub_self]
  have hz : ∑ z, A * gram (Y z) * Aᴴ = 0 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, ha, Matrix.zero_mul]
  have hp z : 0 ≤ A * gram (Y z) * Aᴴ :=
    ((gram_pos _).mul_mul_conjTranspose_same A).nonneg
  have he : A * Y y * (A * Y y)ᴴ = 0 := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A (Y y)]
    exact (sum_eq_zero_iff_of_nonneg (fun z _ => hp z)).mp hz y (mem_univ _)
  have hy : A * Y y = 0 :=
    trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [he, Matrix.trace_zero])
  unfold A gram at hy
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hy
  refine ⟨Xᴴ * W * Y y, ?_⟩
  simpa only [Matrix.mul_assoc] using hy.symm

variable (X : D → Matrix I J ℂ) (Y : L → D → Matrix I K ℂ)

omit [DecidableEq I] [Fintype I] in
theorem pool_gram_sum (hsum : ∀ d, ∑ y, gram (Y y d) = gram (X d)) :
    ∑ y, gram (pool (Y y)) = gram (pool X) := by
  simp_rw [pool_gram]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => hsum d

/-- This entropy difference is `I(y : d | work)` multiplied by the
total mass. It also covers zero-mass ensembles. -/
def forgetInfo : ℝ :=
  (∑ d, (entropy (gram (X d)) - ∑ y, entropy (gram (Y y d)))) -
    (entropy (gram (pool X)) - ∑ y, entropy (gram (pool (Y y))))

theorem relative_forget_sum (hsum : ∀ d, ∑ y, gram (Y y d) = gram (X d)) :
    (∑ y, ((∑ d, relative (gram_pos (X d)) (gram_pos (Y y d))) -
      relative (gram_pos (pool X)) (gram_pos (pool (Y y))))) = forgetInfo X Y := by
  have he (d : D) := relative_sum (gram_pos (X d)) (fun y => gram_pos (Y y d)) (hsum d)
  have he' := relative_sum (gram_pos (pool X)) (fun y => gram_pos (pool (Y y)))
    (pool_gram_sum X Y hsum)
  rw [sum_sub_distrib, he', sum_comm]
  simp_rw [he]
  rw [sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← pool_gram X,
    forgetInfo]
  ring

variable [DecidableEq D] [DecidableEq K]

/-- A zero scale gives zero output on both sides. The entropy drop
is nonnegative by the same estimate at scale one. -/
theorem average_forget_pool_nonneg (V : D → Matrix I K ℂ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ d, ∃ R : Matrix J K ℂ, V d = X d * R) :
    (∑ d, hs (X d * average (X d) (V d) u -
      (pool X * average (pool X) (pool V) u).submatrix id (Prod.mk d))) ≤
      8 * ((∑ d, relative (gram_pos (X d)) (gram_pos (V d))) -
        relative (gram_pos (pool X)) (gram_pos (pool V))) := by
  rcases hu.eq_or_lt with he | hu
  · subst u
    have hn := average_forget_pool X V zero_lt_one h
    have hn' := (sum_nonneg (fun _ _ => sum_nonneg fun _ _ =>
      Resolvent.mass_nonneg _)).trans hn
    simpa [average, multiplier, hs, mass] using hn'
  exact average_forget_pool X V hu h

/-- The scale may depend on the outcome but not on the record that is
forgotten. No probability normalization or full-rank assumption is used. -/
theorem average_forget_info (hsum : ∀ d, ∑ y, gram (Y y d) = gram (X d))
    (u : L → ℝ) (hu : ∀ y, 0 ≤ u y) :
    (∑ y, ∑ d, hs (X d * average (X d) (Y y d) (u y) -
      (pool X * average (pool X) (pool (Y y)) (u y)).submatrix id (Prod.mk d))) ≤
      8 * forgetInfo X Y := by
  rw [← relative_forget_sum X Y hsum, Finset.mul_sum]
  refine sum_le_sum fun y _ => average_forget_pool_nonneg X (Y y) (hu y) fun d => ?_
  exact right_of_gram_sum (X d) (fun z => Y z d) (hsum d) y

end
end Collision.CubeRoot.LocalFit
