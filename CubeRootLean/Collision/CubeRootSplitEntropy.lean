module

public import Collision.CubeRootWorkScale
public import Collision.CubeRootForgetInfo
public import Collision.CubeRootSampleBudget
import Mathlib.Tactic

/-! # Entropy of a record given the quantum work

Retaining one classical outcome adds between zero and log of its
alphabet size times the mass. The estimate also holds for null blocks.
Diagonalizing the column Grams before pooling proves the lower bound.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real
open scoped ComplexOrder BigOperators
noncomputable section

variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype D]

theorem entropy_le_split (X : D → Matrix I J ℂ) :
    entropy (∑ d, gram (X d)) ≤ ∑ d, entropy (gram (X d)) := by
  classical
  let h d := (Matrix.posSemidef_conjTranspose_mul_self (X d)).isHermitian
  let U d := (h d).eigenvectorUnitary
  let Y d := X d * (U d : Matrix J J ℂ)
  have hY (d) : gram (Y d) = gram (X d) := by
    have hu : (U d : Matrix J J ℂ) * (U d : Matrix J J ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self (U d)
    unfold Y
    rw [gram, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (X d)ᴴ,
      hu, Matrix.one_mul]
    rfl
  have hd (d : D) (j : J) : ((pool Y)ᴴ * pool Y) (d,j) (d,j) =
      ↑((h d).eigenvalues j) := by
    have he : (Y d)ᴴ * Y d = Matrix.diagonal (RCLike.ofReal ∘ (h d).eigenvalues) := by
      have hh := (h d).conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply] at hh
      simpa only [Y, U, conjTranspose_mul, Unitary.coe_star, star_star, Matrix.mul_assoc]
        using! hh
    have hg := congrArg (fun M : Matrix J J ℂ => M j j) he
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hg
    exact hg
  have hu := entropy_le_entries (Matrix.posSemidef_conjTranspose_mul_self (pool Y))
  rw [← entropy_gram, ← gram, pool_gram] at hu
  simp only [hY, Fintype.sum_prod_type, hd, Complex.ofReal_re] at hu
  refine hu.trans_eq (sum_congr rfl fun d _ => ?_)
  rw [gram, entropy_gram, entropy_spectrum (h d)]

theorem split_le_entropy [Nonempty D] (X : D → Matrix I J ℂ) :
    (∑ d, entropy (gram (X d))) - entropy (∑ d, gram (X d)) ≤
    (∑ d, gram (X d)).trace.re * log (Fintype.card D) := by
  have h := entropy_concave (fun d => gram (X d)) fun _ => gram_pos _
  have he : (𝔼 d, gram (X d)) =
      (Fintype.card D : ℝ)⁻¹ • (∑ d, gram (X d)) := by
    ext i j
    simp only [expect, card_univ, Matrix.smul_apply, NNRat.smul_def, NNRat.cast_inv,
      NNRat.cast_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hp : (∑ d, gram (X d)).PosSemidef := by rw [← pool_gram]; exact gram_pos _
  rw [he, entropy_smul (by positivity) hp, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, negMulLog, log_inv] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card D : ℝ)⁻¹)).mp
  linarith only [h]

end
end Collision.CubeRoot.LocalFit
