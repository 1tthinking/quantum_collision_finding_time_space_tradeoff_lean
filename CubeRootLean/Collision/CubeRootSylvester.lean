module

public import Collision.CubeRootChanges
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # A resolvent for the local change of state

For work Gram matrices Q and P we solve s Q F + F P = P, with s > 0.
Writing F = W P gives a right multiplier X* W Y even if the matrices
are singular. On a common zero eigenspace the reciprocal is defined as zero.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix
open scoped ComplexOrder BigOperators
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef) {s : ℝ}

abbrev eigen (h : Q.PosSemidef) := h.isHermitian.eigenvalues
abbrev basis (h : Q.PosSemidef) := h.isHermitian.eigenvectorUnitary

def overlap := star (basis hq).val * (basis hp).val

def kernel (s : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => overlap hq hp i j / (↑(s * eigen hq i + eigen hp j) : ℂ)

def solve (s : ℝ) : Matrix I I ℂ :=
  (basis hq).val * kernel hq hp s * star (basis hp).val

def fit (s : ℝ) := solve hq hp s * P

theorem eigen_right : Q * (basis hq).val =
    (basis hq).val * diagonal (fun i => (eigen hq i : ℂ)) := by
  conv_lhs => lhs; rw [hq.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rfl

theorem eigen_left : star (basis hq).val * Q =
    diagonal (fun i => (eigen hq i : ℂ)) * star (basis hq).val := by
  conv_lhs => rhs; rw [hq.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rfl

theorem solve_in_basis (s : ℝ) :
    star (basis hq).val * solve hq hp s * (basis hp).val = kernel hq hp s := by
  unfold solve
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

theorem fit_in_basis (s : ℝ) :
    star (basis hq).val * fit hq hp s * (basis hp).val =
      kernel hq hp s * diagonal (fun i => (eigen hp i : ℂ)) := by
  rw [fit, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, eigen_right, ← Matrix.mul_assoc,
    solve_in_basis]

theorem basis_ext (U V : unitaryGroup I ℂ) {A B : Matrix I I ℂ}
    (he : star U.val * A * V.val = star U.val * B * V.val) : A = B := by
  have h := congrArg (fun M => U.val * M * star V.val) he
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hv : V.val * star V.val = 1 := Unitary.coe_mul_star_self V
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc, hv, Matrix.mul_one] using h

theorem equation (hs : 0 < s) :
    s • (Q * fit hq hp s) + fit hq hp s * P = P := by
  apply basis_ext (basis hq) (basis hp)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc _ Q, eigen_left, Matrix.mul_assoc (diagonal _),
    Matrix.mul_assoc (diagonal _), fit_in_basis,
    ← Matrix.mul_assoc _ (fit _ _ _) P, Matrix.mul_assoc _ P, eigen_right,
    ← Matrix.mul_assoc _ (basis hp).val, fit_in_basis,
    Matrix.mul_assoc _ P, eigen_right, ← Matrix.mul_assoc _ (basis hp).val]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.diagonal_mul,
    Matrix.mul_diagonal, kernel, Matrix.of_apply, overlap]
  by_cases hpj : eigen hp j = 0
  · simp [hpj]
  have hy : 0 < eigen hp j := lt_of_le_of_ne (hp.eigenvalues_nonneg j) (Ne.symm hpj)
  have hd : (↑(s * eigen hq i + eigen hp j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hq.eigenvalues_nonneg _)) hy))
  field_simp
  push_cast
  ring

omit [DecidableEq I] in
theorem gram_cancel {M : Matrix I I ℂ} {Y : Matrix I K ℂ}
    (he : M * (Y * Yᴴ) = Y * Yᴴ) : M * Y = Y := by
  have h : (M * Y - Y) * (M * Y - Y)ᴴ = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.mul_assoc M Y Yᴴ, he, sub_self, Matrix.zero_mul, sub_zero]
  have hz := (Matrix.conjTranspose_mul_self_eq_zero (A := (M * Y - Y)ᴴ)).mp
    (by rw [conjTranspose_conjTranspose]; exact h)
  exact sub_eq_zero.mp (by simpa using congrArg Matrix.conjTranspose hz)

variable (X : Matrix I J ℂ) (Y : Matrix I K ℂ)

def gram (X : Matrix I J ℂ) := X * Xᴴ
omit [DecidableEq I] [Fintype I] in
theorem gram_pos : (gram X).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

/-- The scale has yet to be multiplied into the right multiplier. -/
def right (s : ℝ) := Xᴴ * solve (gram_pos X) (gram_pos Y) s * Y

theorem on_columns (hs : 0 < s) :
    s • (gram X * solve (gram_pos X) (gram_pos Y) s) * Y +
      fit (gram_pos X) (gram_pos Y) s * Y = Y := by
  rw [← Matrix.add_mul]
  apply gram_cancel
  simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, fit, gram] using
    equation (gram_pos X) (gram_pos Y) hs

theorem output (hs : 0 < s) :
    s • (X * right X Y s) = Y - fit (gram_pos X) (gram_pos Y) s * Y := by
  rw [eq_sub_iff_add_eq]
  simpa only [right, gram, Matrix.smul_mul, Matrix.mul_assoc] using on_columns X Y hs

theorem right_equation (hs : 0 < s) :
    s • ((Xᴴ * X) * right X Y s) + right X Y s * (Yᴴ * Y) = Xᴴ * Y := by
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    fit, gram, right] using congrArg (Xᴴ * ·) (on_columns X Y hs)

end
end Collision.CubeRoot.LocalFit
