module

public import Collision.CubeRootPrefixSector
public import Collision.CubeRootSampleForget
import all Collision.CubeRootPrefixSector
import Mathlib.Tactic

/-! # Classical entropy of a sparse sector label

The unnormalized estimate allows the sector mass to be zero and
charges the logarithmic term only on the nonpooled labels.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Real Finset Matrix
open scoped BigOperators Classical
noncomputable section

variable {B I J : Type} [Fintype B] [DecidableEq B] [Fintype I] [Fintype J]

omit [DecidableEq B] in
theorem sparse_entropy {a : ℝ} (ha : 0 < a) (p : Option B → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∑ j, negMulLog (p j)) - negMulLog (∑ j, p j) ≤
      (Fintype.card B : ℝ) * a⁻¹ * (∑ j, p j) + log a * ∑ j, p (some j) := by
  let t := ∑ j, p j
  have ht : 0 ≤ t := sum_nonneg fun j _ => hp j
  rcases ht.eq_or_lt with hz | ht'
  · have he : ∀ j, p j = 0 :=
      fun j => (sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hz.symm j (mem_univ _)
    simp [he]
  let q (j : Option B) := t⁻¹ * p j
  have hq : ∑ j, q j = 1 := by
    unfold q
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht'.ne'
  have h := Records.pooled q (fun j => mul_nonneg (by positivity) (hp j)) hq ha
  have he : (∑ j, negMulLog (q j)) =
      t⁻¹ * ((∑ j, negMulLog (p j)) - negMulLog t) := by
    simp only [q, negMulLog_mul, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold t negMulLog
    rw [log_inv]
    ring
  rw [he] at h
  simp only [q, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr ht')).mp
  refine h.trans_eq ?_
  change _ = t⁻¹ * (Fintype.card B * a⁻¹ * t + _)
  rw [mul_add, mul_left_comm _ (Fintype.card B * a⁻¹), inv_mul_cancel₀ ht'.ne', mul_one,
    mul_left_comm t⁻¹ (log a)]

def rowsOf (X : Matrix I J ℂ) (g : I → B) (d : B) :=
  Matrix.of fun i j => if g i = d then X i j else 0

omit [Fintype B] in
theorem hs_rowsOf (X : Matrix I J ℂ) (g : I → B) (d : B) :
    hs (rowsOf X g d) = blockProb g (gram X) d := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = d
  · simp only [rowsOf, mass, of_apply, ite_eq_left h, gram, Matrix.mul_apply,
      Complex.re_sum, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp [mass, rowsOf, h]

end
end Collision.CubeRoot.LocalFit
