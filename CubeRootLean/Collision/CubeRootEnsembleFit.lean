module

public import Collision.CubeRootEqual
public import Collision.CubeRootDomination
public import Collision.CubeRootEnsembleRelative
import Mathlib.Tactic

/-! # Fitting all members of a work ensemble

The scale for each block is the square root of its fraction of the total
mass. Summing the trace-matched fit estimates cancels the relative-entropy
trace corrections. No block, including the total, needs positive mass.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] {Q A : Matrix I I ℂ} {P : L → Matrix I I ℂ}

/-- Every positive summand is supported on the total. -/
theorem supported_of_sum (hq : Q.PosSemidef) (hp : ∀ i, (P i).PosSemidef)
    (hsum : ∑ i, P i = Q) (i : L) : supported hq (hp i) := by
  apply supported_of_ker
  intro x hx
  have he := hq.dotProduct_mulVec_zero_iff.mpr hx
  rw [← hsum, sum_mulVec, dotProduct_sum] at he
  apply (hp i).dotProduct_mulVec_zero_iff.mp
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => (hp j).dotProduct_mulVec_nonneg x)).mp he i
    (mem_univ i)

/-- At scale zero the relative term consists only of the trace correction,
which is cancelled by the definition of scaled relative entropy. -/
theorem scaledRelative_zero (hq : Q.PosSemidef) (ha : A.PosSemidef) (ht : A.trace.re = 0) :
    scaledRelative hq ha 0 = 0 := by
  have hz (j : I) : eigen ha j = 0 := by
    have he := (trace_eigen ha).symm.trans ht
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => ha.eigenvalues_nonneg k)).mp he j (mem_univ j)
  simp [scaledRelative, relative, hz, ht]

variable (X : Matrix I J ℂ) [DecidableEq K]

/-- Extend the scalar fit to zero mass. -/
theorem average_equal_nonneg (Y : Matrix I K ℂ) {u : ℝ} (hu : 0 ≤ u)
    (ht : (gram Y).trace.re = u^2 * (gram X).trace.re)
    (hsup : supported (gram_pos X) (gram_pos Y)) :
    hs (X * average X Y u - Y) ≤ 8 * scaledRelative (gram_pos X) (gram_pos Y) u := by
  rcases hu.eq_or_lt with he | hu
  · subst u
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at ht
    have hy : Y = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp
      (Complex.ext ht (gram_pos Y).trace_nonneg.2.symm)
    rw [scaledRelative_zero _ _ ht, hy]
    simp [average, multiplier, hs, mass]
  exact average_equal X Y hu ht hsup

variable (Y : L → Matrix I K ℂ)

/-- The summed squared fit error is controlled by the information of the
ensemble. The scales may be chosen arbitrarily on an all-zero ensemble. -/
theorem average_ensemble_of_probs (hsum : ∑ i, gram (Y i) = gram X) (p : L → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, (gram (Y i)).trace.re = p i * (gram X).trace.re) :
    (∑ i, hs (X * average X (Y i) (√(p i)) - Y i)) ≤
      8 * (entropy (gram X) - (∑ i, entropy (gram (Y i))) -
        ∑ i, (gram (Y i)).trace.re * log (p i)) := by
  have hpos (i : L) : (gram (Y i)).PosSemidef := gram_pos _
  have he (i : L) := average_equal_nonneg X (Y i) (sqrt_nonneg (p i))
    (by rw [sq_sqrt (hp i), ht i]) (supported_of_sum (gram_pos X) hpos hsum i)
  have ht' : ∑ i, (gram (Y i)).trace.re = (gram X).trace.re := by
    rw [← hsum, trace_sum, Complex.re_sum]
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [← mul_sum]
  congr 1
  simp only [scaledRelative, sq_sqrt (hp _), sum_sub_distrib, sum_add_distrib, ht', sum_const,
    card_univ, nsmul_eq_mul, relative_sum (gram_pos X) hpos hsum]
  ring

/-- Trace-matched fit for an ensemble of arbitrary rectangular messages.
The formula uses Lean's real division at zero, so it includes the zero
ensemble without a separate convention for its probabilities. -/
theorem average_ensemble (hsum : ∑ i, gram (Y i) = gram X) :
    let p := fun i => (gram (Y i)).trace.re / (gram X).trace.re
    (∑ i, hs (X * average X (Y i) (√(p i)) - Y i)) ≤
      8 * (entropy (gram X) - (∑ i, entropy (gram (Y i))) -
        ∑ i, (gram (Y i)).trace.re * log (p i)) := by
  intro p
  have hn (i : L) : 0 ≤ (gram (Y i)).trace.re := (gram_pos _).trace_nonneg.1
  apply average_ensemble_of_probs X Y hsum p
  · exact fun i => div_nonneg (hn i) (gram_pos _).trace_nonneg.1
  intro i
  by_cases hz : (gram X).trace.re = 0
  · have he : ∑ j, (gram (Y j)).trace.re = 0 := by
      rw [← Complex.re_sum, ← trace_sum, hsum, hz]
    rw [hz, mul_zero]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (mem_univ i)
  exact (div_mul_cancel₀ _ hz).symm

end
end Collision.CubeRoot.LocalFit
