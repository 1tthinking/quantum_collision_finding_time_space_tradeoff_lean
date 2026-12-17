module

public import Collision.CubeRootRecordFit
import Mathlib.Tactic

/-! # Work entropy conditional on a record

For a block with positive trace the potential is the entropy of its
normalized state multiplied by the mass of that block. Writing it without
division makes the same formula apply to null blocks.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Real Matrix
open scoped BigOperators ComplexOrder
noncomputable section

variable {I J K V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq I] {P : Matrix I I ℂ}

def workPotential (P : Matrix I I ℂ) : ℝ := entropy P + P.trace.re * log P.trace.re

/-- All nonzero eigenvalues lie between zero and the trace. -/
theorem workPotential_nonneg (hp : P.PosSemidef) : 0 ≤ workPotential P := by
  have he : ∑ j, eigen hp j = P.trace.re := (trace_eigen hp).symm
  have hg : workPotential P = ∑ j, eigen hp j * (log P.trace.re - log (eigen hp j)) := by
    rw [workPotential, entropy_spectrum hp.isHermitian]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, he, negMulLog, neg_mul, sum_neg_distrib,
      eigen]
    ring
  rw [hg]
  refine sum_nonneg fun j _ => ?_
  have hn : 0 ≤ eigen hp j := hp.eigenvalues_nonneg j
  rcases hn.eq_or_lt with hz | hz
  · rw [← hz, zero_mul]
  have hb : eigen hp j ≤ P.trace.re :=
    (single_le_sum (fun k _ => hp.eigenvalues_nonneg k) (mem_univ j)).trans_eq he
  exact mul_nonneg hz.le (sub_nonneg.mpr (log_le_log hz hb))

theorem workPotential_le_entropy (hp : P.PosSemidef) (ht : P.trace.re ≤ 1) :
    workPotential P ≤ entropy P := by
  have h : 0 ≤ P.trace.re := hp.trace_nonneg.1
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h (log_nonpos h ht))

@[simp] theorem workPotential_zero (I : Type) [Fintype I] [DecidableEq I] :
    workPotential (0 : Matrix I I ℂ) = 0 := by
  have hp : (0 : Matrix I I ℂ).PosSemidef := PosSemidef.zero
  have ht : ∑ j, eigen hp j = 0 := by rw [← trace_eigen, trace_zero, Complex.zero_re]
  have he (j : I) : hp.isHermitian.eigenvalues j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => hp.eigenvalues_nonneg i)).mp ht j (mem_univ j)
  simp only [workPotential, entropy_spectrum hp.isHermitian, he, negMulLog_zero, sum_const_zero,
    trace_zero, Complex.zero_re, zero_mul, add_zero]

variable (X : Matrix I J ℂ) (Y : Option V → Matrix I K ℂ) (p : Option V → ℝ)
  (hsum : ∑ y, gram (Y y) = gram X) (hp : ∀ y, 0 ≤ p y)
  (ht : ∀ y, (gram (Y y)).trace.re = p y * (gram X).trace.re)

include hsum hp ht

/-- Splitting the columns by the record decreases the conditional work
potential by exactly the information of that record. -/
theorem information_split :
    recordInformation X Y p = workPotential (gram X) - ∑ y, workPotential (gram (Y y)) := by
  have hq : ∑ y, (gram (Y y)).trace.re = (gram X).trace.re := by
    rw [← hsum, trace_sum, Complex.re_sum]
  have he (y : Option V) :
      (gram (Y y)).trace.re * log (gram (Y y)).trace.re =
        (gram (Y y)).trace.re * log (p y) +
        (gram (Y y)).trace.re * log (gram X).trace.re := by
    rw [ht y]
    rcases (hp y).eq_or_lt with hy | hy
    · simp [← hy]
    by_cases hx : (gram X).trace.re = 0
    · simp [hx]
    rw [log_mul hy.ne' hx, mul_add]
  simp only [recordInformation, workPotential, he, sum_add_distrib, ← sum_mul, hq]
  ring

theorem recordInformation_nonneg : 0 ≤ recordInformation X Y p := by
  classical
  have h : 0 ≤ 8 * recordInformation X Y p :=
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans
      (average_ensemble_of_probs X Y hsum p hp ht)
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 8)

end
end Collision.CubeRoot.LocalFit
