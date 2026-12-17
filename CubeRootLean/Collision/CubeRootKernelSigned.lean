module

public import Collision.CubeRootSpectralData
import Mathlib.Tactic

/-! # Centering and positivity of the signed spectral Gram matrix

The two operator families resolve the identity. Concatenating the first
with the negative of the second produces a family summing to zero.
Its real Gram matrix is positive semidefinite and has zero row and
column sums.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix
open scoped ComplexOrder
noncomputable section

variable {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι]
  {P : Matrix I I ℂ} {A B : ι → Matrix I I ℂ}

theorem dg_total (P : Matrix I I ℂ) (ha : ∑ i, A i = 1) (hb : ∑ i, B i = 1) :
    (∑ i, ∑ j, dg P A B i j) = P.trace.re := by
  simp only [dg, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    ← Matrix.conjTranspose_sum, hb, ha, Matrix.conjTranspose_one, Matrix.mul_one]

omit [DecidableEq I] [Fintype ι] in
theorem dg_symm (hp : P.PosSemidef) (A B : ι → Matrix I I ℂ) (i j : ι) :
    dg P A B i j = dg P B A j i := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (P * (A i)ᴴ * B j))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hp.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Complex.star_def,
    Complex.conj_re] at h
  exact h.symm

omit [DecidableEq I] in
theorem dg_pos (hp : P.PosSemidef) (A : ι → Matrix I I ℂ) (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (u i * u j) * dg P A A i j := by
  let Z := ∑ i, u i • A i
  have he : (∑ i, ∑ j, (u i * u j) * dg P A A i j) = (P * Zᴴ * Z).trace.re := by
    unfold Z
    rw [conjTranspose_sum, Matrix.mul_sum _ _ P, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, conjTranspose_smul,
      star_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul, dg]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he, Matrix.trace_mul_cycle]
  exact (hp.mul_mul_conjTranspose_same Z).trace_nonneg.1

def signedOp (A B : ι → Matrix I I ℂ) : ι ⊕ ι → Matrix I I ℂ :=
  Sum.elim A (-B)

omit [Fintype I] in
theorem signedOp_total (ha : ∑ i, A i = 1) (hb : ∑ i, B i = 1) :
    ∑ i, signedOp A B i = 0 := by
  simp only [signedOp, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, sum_neg_distrib, ha, hb, add_neg_cancel]

omit [DecidableEq I] [Fintype ι] in
theorem signedGram_dg (hp : P.PosSemidef) (A B : ι → Matrix I I ℂ) :
    signedGram (dg P A A) (dg P B B) (dg P A B) =
      dg P (signedOp A B) (signedOp A B) := by
  funext i j
  cases i <;> cases j
  · rfl
  · simp [signedGram, signedOp, dg]
  · rw [signedGram, dg_symm hp A B]
    simp [signedOp, dg]
  · simp [signedGram, signedOp, dg]

theorem signedGram_dg_row (hp : P.PosSemidef) (ha : ∑ i, A i = 1)
    (hb : ∑ i, B i = 1) (i : ι ⊕ ι) :
    ∑ j, signedGram (dg P A A) (dg P B B) (dg P A B) i j = 0 := by
  rw [signedGram_dg hp]
  simp only [dg, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    signedOp_total ha hb, Matrix.mul_zero, trace_zero, Complex.zero_re]

theorem signedGram_dg_col (hp : P.PosSemidef) (ha : ∑ i, A i = 1)
    (hb : ∑ i, B i = 1) (j : ι ⊕ ι) :
    ∑ i, signedGram (dg P A A) (dg P B B) (dg P A B) i j = 0 := by
  rw [signedGram_dg hp]
  simp only [dg, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    ← Matrix.mul_sum, ← conjTranspose_sum, signedOp_total ha hb,
    conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, trace_zero, Complex.zero_re]

omit [DecidableEq I] in
theorem signedGram_dg_pos (hp : P.PosSemidef) (A B : ι → Matrix I I ℂ)
    (u : ι ⊕ ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (u i * u j) * signedGram (dg P A A) (dg P B B) (dg P A B) i j := by
  rw [signedGram_dg hp]
  exact dg_pos hp _ _

end
end Collision.CubeRoot.Kernel
