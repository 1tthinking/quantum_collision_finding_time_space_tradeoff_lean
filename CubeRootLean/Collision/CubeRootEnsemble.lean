module

public import Collision.CubeRootEntropy
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Entropy of a uniform classical–quantum ensemble

The classical register labels the diagonal blocks. Their characteristic
polynomials multiply, so the spectrum is the union of the scaled spectra,
including multiplicities and zero eigenvalues.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix Real Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
noncomputable section

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (A : I → Matrix R R ℂ)

/-- Preserve a classical label alongside the state drawn with that label. -/
def ensemble : Matrix (I × R) (I × R) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then (Fintype.card I : ℝ)⁻¹ • A a.1 a.2 b.2 else 0

theorem ensemble_pos (ha : ∀ i, (A i).PosSemidef) : (ensemble A).PosSemidef := by
  let B (i : I) := (Fintype.card I : ℝ)⁻¹ • A i
  have hb (i : I) : (B i).PosSemidef := (ha i).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  choose M hM using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hb i).nonneg
  have h : (blockDiagonal B).PosSemidef := by
    have he : blockDiagonal B = (blockDiagonal M)ᴴ * blockDiagonal M := by
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      exact congrArg blockDiagonal (funext hM)
    rw [he]
    exact posSemidef_conjTranspose_mul_self _
  exact h.submatrix Prod.swap

omit [DecidableEq R] in
theorem ensemble_trace [Nonempty I] (ht : ∀ i, (A i).trace = 1) : (ensemble A).trace = 1 := by
  calc
    _ = ∑ i, (Fintype.card I : ℝ)⁻¹ • (A i).trace := by
      simp only [trace, diag_apply, Fintype.sum_prod_type, ensemble, Matrix.of_apply,
        ite_true, smul_sum]
    _ = 1 := by simp [ht, Complex.real_smul, Fintype.card_ne_zero]

private theorem block_charpoly (B : I → Matrix R R ℂ) :
    (blockDiagonal B).charpoly = ∏ i, (B i).charpoly := by
  have he : (blockDiagonal B).charmatrix = blockDiagonal fun i => (B i).charmatrix := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      simp [charmatrix_apply, diagonal_apply]
    · simp [blockDiagonal_apply, hij]
  rw [charpoly, he, det_blockDiagonal]
  rfl

private theorem scaled_charpoly {B : Matrix R R ℂ} (hB : B.IsHermitian) (t : ℝ) :
    (t • B).charpoly = ∏ j, (X - C ((t * hB.eigenvalues j : ℝ) : ℂ)) := by
  conv_lhs =>
    rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul,
      ← Matrix.mul_smul, charpoly_mul_comm, ← mul_assoc]
  simp [← diagonal_smul, charpoly_diagonal, Complex.real_smul]

private theorem ensemble_charpoly (ha : ∀ i, (A i).PosSemidef) :
    (ensemble A).charpoly = ∏ x : I × R,
      (X - C (((Fintype.card I : ℝ)⁻¹ * (ha x.1).isHermitian.eigenvalues x.2 : ℝ) : ℂ)) := by
  let B (i : I) := (Fintype.card I : ℝ)⁻¹ • A i
  have he : ensemble A =
      reindex (Equiv.prodComm R I) (Equiv.prodComm R I) (blockDiagonal B) := rfl
  rw [he, charpoly_reindex, block_charpoly, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => scaled_charpoly (ha i).isHermitian _

private theorem entropy_from_charpoly {B : Matrix R R ℂ} (hB : B.IsHermitian)
    (v : R → ℝ) (hv : B.charpoly = ∏ i, (X - C (v i : ℂ))) :
    entropy B = ∑ i, negMulLog (v i) := by
  have hr : B.charpoly.roots = Multiset.map (fun i => (v i : ℂ)) univ.val := by
    rw [hv, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hB.roots_charpoly_eq_eigenvalues] at hr
  have h := congrArg (fun s : Multiset ℂ => (s.map fun z => negMulLog z.re).sum) hr
  rw [entropy_spectrum hB]
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re, Finset.sum_map_val] using h

/-- The entropy of a uniform ensemble equals the classical label entropy
plus the average entropy of the states. -/
theorem entropy_ensemble [Nonempty I] (ha : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) :
    entropy (ensemble A) = log (Fintype.card I) + (𝔼 i, entropy (A i)) := by
  have hsum (i : I) : ∑ j, (ha i).isHermitian.eigenvalues j = 1 := by
    have h := congrArg Complex.re (ht i)
    rw [(ha i).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum] at h
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.one_re] using h
  rw [entropy_from_charpoly (ensemble_pos A ha).isHermitian _ (ensemble_charpoly A ha),
    Fintype.sum_prod_type]
  have hblock (i : I) (t : ℝ) :
      (∑ j, negMulLog (t * (ha i).isHermitian.eigenvalues j)) =
      negMulLog t + t * entropy (A i) := by
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hsum, one_mul,
      entropy_spectrum (ha i).isHermitian]
  simp_rw [hblock]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp [negMulLog, log_inv, Fintype.card_ne_zero]

end
end Collision.CubeRoot
