module

public import Collision.CubeRootMixture
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! # Entropy of a mixture of work states

The proof diagonalizes the mixture. The diagonal of each summand in
that basis is obtained by a doubly stochastic matrix from its spectrum.
Scalar concavity applies first to this change of basis and then to the
mixture. Neither step requires the matrices to be invertible.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Matrix
open scoped ComplexOrder BigOperators
noncomputable section

variable {R J I : Type} [Fintype R] [DecidableEq R] [Fintype J] [Fintype I]

/-- Spectral entropy in nats, with zero assigned off the Hermitian cone. -/
def entropy (P : Matrix R R ℂ) : ℝ := by
  classical
  exact if h : P.IsHermitian then ∑ i, -(h.eigenvalues i) * log (h.eigenvalues i) else 0

variable {P : Matrix R R ℂ}

theorem entropy_spectrum (hP : P.IsHermitian) :
    entropy P = ∑ i, negMulLog (hP.eigenvalues i) := by
  rw [entropy, dite_eq_left hP, negMulLog_def]

theorem entropy_work (A : Matrix R J ℂ) :
    entropy (A * A.conjTranspose) = Circuit.workEntropy A := by
  rw [entropy_spectrum (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian,
    negMulLog_def]
  rfl

theorem entropy_nonneg (hP : P.PosSemidef) (ht : P.trace.re ≤ 1) : 0 ≤ entropy P := by
  rw [entropy_spectrum hP.isHermitian]
  rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum] at ht
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at ht
  exact sum_nonneg fun i _ => negMulLog_nonneg (hP.eigenvalues_nonneg i)
    ((single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (mem_univ i)).trans ht)

private theorem rows_sum (U : unitaryGroup R ℂ) (i : R) :
    ∑ j, ‖U i j‖^2 = 1 := by
  have h : (U : Matrix R R ℂ) * star (U : Matrix R R ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have he := congrArg (fun M : Matrix R R ℂ => (M i i).re) h
  simpa only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.one_re] using he

theorem cols_sum (U : unitaryGroup R ℂ) (j : R) :
    ∑ i, ‖U i j‖^2 = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_apply, norm_star] using rows_sum (star U) j

/-- Diagonal measurement in a fixed basis is real linear. -/
private def readEntry (U : unitaryGroup R ℂ) (i : R) : Matrix R R ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm.comp (Matrix.entryLinearMap ℝ ℂ i i)).comp
    ((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toLinearMap.restrictScalars ℝ)

private theorem readEntry_eq (U : unitaryGroup R ℂ) (i : R) (P : Matrix R R ℂ) :
    readEntry U i P = ((Unitary.conjStarAlgAut ℂ _ U P) i i).re := rfl

private theorem readEntry_diag (U : unitaryGroup R ℂ) (i : R) (v : R → ℝ) :
    readEntry U i (Matrix.diagonal (RCLike.ofReal ∘ v)) =
      ∑ j, ‖U i j‖^2 * v j := by
  rw [readEntry_eq, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, mul_right_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem readEntry_spectrum (U : unitaryGroup R ℂ) (hP : P.IsHermitian) (i : R) :
    readEntry U i P =
      ∑ j, ‖(U * hP.eigenvectorUnitary : unitaryGroup R ℂ) i j‖^2 * hP.eigenvalues j := by
  conv_lhs => rw [readEntry_eq, hP.spectral_theorem, ← Unitary.conjStarAlgAut_mul_apply]
  exact readEntry_diag (U * hP.eigenvectorUnitary) i hP.eigenvalues

private theorem readEntry_nonneg (U : unitaryGroup R ℂ) (hP : P.PosSemidef) (i : R) :
    0 ≤ readEntry U i P := by
  rw [readEntry_spectrum U hP.isHermitian]
  exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hP.eigenvalues_nonneg j)

/-- The diagonal in any fixed basis has entropy at least that of the spectrum. -/
private theorem entropy_le_diagonal (U : unitaryGroup R ℂ) (hP : P.PosSemidef) :
    entropy P ≤ ∑ i, negMulLog (readEntry U i P) := by
  let V := U * hP.isHermitian.eigenvectorUnitary
  let p := hP.isHermitian.eigenvalues
  rw [entropy_spectrum hP.isHermitian]
  calc
    _ = ∑ i, ∑ j, ‖V i j‖^2 * negMulLog (p j) := by
      rw [sum_comm]
      simp only [← sum_mul, cols_sum, one_mul, p]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [readEntry_spectrum U hP.isHermitian]
      exact Real.concaveOn_negMulLog.le_map_sum (w := fun j => ‖V i j‖^2)
        (p := p) (fun _ _ => sq_nonneg _) (rows_sum V i) (fun j _ => hP.eigenvalues_nonneg j)

/-- Reading a positive matrix in the coordinate basis can only increase
the entropy. -/
theorem entropy_le_entries (hP : P.PosSemidef) :
    entropy P ≤ ∑ i, negMulLog (P i i).re := by
  simpa only [readEntry_eq, Unitary.conjStarAlgAut_apply, show ((1 : unitaryGroup R ℂ) : Matrix R R ℂ) = 1 from rfl,
    star_one, one_mul, mul_one] using entropy_le_diagonal 1 hP

variable [Nonempty I]

private theorem scalar_jensen (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (𝔼 i, negMulLog (p i)) ≤ negMulLog (𝔼 i, p i) := by
  have h := Real.concaveOn_negMulLog.le_map_sum
    (t := univ) (w := fun _ : I => (Fintype.card I : ℝ)⁻¹)
    (p := p) (by intros; positivity) (by simp [Fintype.card_ne_zero])
    (fun i _ => hp i)
  simpa only [smul_eq_mul, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using h

/-- Concavity of spectral entropy for a uniform finite mixture of positive matrices. -/
theorem entropy_concave (M : I → Matrix R R ℂ) (h : ∀ i, (M i).PosSemidef) :
    (𝔼 i, entropy (M i)) ≤ entropy (𝔼 i, M i) := by
  let hP := (pos_expect M h).isHermitian
  let U := star hP.eigenvectorUnitary
  have he (i : R) : (𝔼 j, readEntry U i (M j)) = hP.eigenvalues i := by
    have hf := map_expect ((readEntry U i).restrictScalars ℚ≥0) M univ
    refine hf.symm.trans ?_
    change readEntry U i (𝔼 j, M j) = _
    rw [readEntry_eq, hP.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_apply_eq,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  apply (expect_le_expect fun i _ => entropy_le_diagonal U (h i)).trans
  rw [expect_sum_comm, entropy_spectrum hP]
  refine sum_le_sum fun i _ => ?_
  rw [← he i]
  exact scalar_jensen _ fun j => readEntry_nonneg U (h j) _

end
end Collision.CubeRoot
