module

public import Collision.CubeRootVariational
import Mathlib.Tactic

/-! # Forgetting the column-block index

Separate blocks each allow a different optimizer. Forgetting the block
index replaces both Gram matrices by their sums and forces a common
optimizer. The score difference bounds the total change in the fits.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix MeasureTheory
open scoped ComplexOrder BigOperators
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {Q P : K → Matrix I I ℂ}
  (hq : ∀ i, (Q i).PosSemidef) (hp : ∀ i, (P i).PosSemidef)

omit [Fintype I] in
include hq in
theorem sum_pos : (∑ i, Q i).PosSemidef :=
  Matrix.posSemidef_sum univ (fun i _ => hq i)

/-- A single competitor has the same score on the pooled Gram matrices
as the sum of its scores on the original blocks. -/
theorem score_sum (Q P : K → Matrix I I ℂ) (s : ℝ) (Z : Matrix I I ℂ) :
    score (∑ i, Q i) (∑ i, P i) s Z = ∑ i, score (Q i) (P i) s Z := by
  simp only [score, pair_energy]
  simp only [pairing, err, conjTranspose_sum,
    Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum, sum_sub_distrib,
    sum_add_distrib]

variable [DecidableEq I]

def forgetGap (s : ℝ) :=
  (∑ i, integrand (hq i) (hp i) s) - integrand (sum_pos hq) (sum_pos hp) s

/-- The trace corrections cancel when passing from the separate scores
to the pooled score. -/
theorem forget_score {s : ℝ} (hs : 0 < s) :
    s * forgetGap hq hp s =
      ∑ i, ((fit (hq i) (hp i) s * P i).trace.re -
        score (Q i) (P i) s (fit (sum_pos hq) (sum_pos hp) s)) := by
  rw [sum_sub_distrib, ← score_sum, score_fit _ _ hs, forgetGap]
  simp only [integrand, ← sum_div, sum_sub_distrib, trace_sum, Complex.re_sum]
  rw [← sub_div, mul_div_cancel₀ _ hs.ne']
  ring

/-- Summed squared discrepancy on the output columns of the individual
blocks. No invertibility or support hypotheses are needed pointwise. -/
theorem forget_error {s : ℝ} (hs : 0 < s) :
    (∑ i, err (P i) (fit (hq i) (hp i) s - fit (sum_pos hq) (sum_pos hp) s)) ≤
      s * forgetGap hq hp s := by
  rw [forget_score hq hp hs]
  exact sum_le_sum fun i _ => score_le (hq i) (hp i) hs _

theorem forget_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ forgetGap hq hp s := by
  apply nonneg_of_mul_nonneg_right _ hs
  exact (sum_nonneg fun i _ => err_nonneg (hp i) _).trans (forget_error hq hp hs)

/-- The integral is precisely the relative entropy lost on discarding
the column-block index, with no normalization of the separate blocks. -/
theorem forget_integral (hsup : ∀ i, supported (hq i) (hp i))
    (hsupSum : supported (sum_pos hq) (sum_pos hp)) :
    IntegrableOn (forgetGap hq hp) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi 0, forgetGap hq hp s) =
        (∑ i, relative (hq i) (hp i)) - relative (sum_pos hq) (sum_pos hp) := by
  have h (i : K) (_ : i ∈ univ) := integrand_integrable (hq i) (hp i) (hsup i)
  have hsum := integrable_finsetSum univ h
  have h' := integrand_integrable _ _ hsupSum
  refine ⟨hsum.sub h', ?_⟩
  unfold forgetGap
  rw [integral_sub hsum h', integral_finsetSum univ h, relative_integral _ _ hsupSum]
  simp_rw [fun i => relative_integral _ _ (hsup i)]
  rw [sum_sub_distrib, sum_add_distrib, trace_sum, trace_sum, Complex.re_sum, Complex.re_sum]
  ring

end
end Collision.CubeRoot.LocalFit
