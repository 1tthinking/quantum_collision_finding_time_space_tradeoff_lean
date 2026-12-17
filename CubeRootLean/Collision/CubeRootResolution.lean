module

public import Collision.CubeRootSpectralData
public import Collision.CubeRootRelative
import Mathlib.Tactic

/-! # Spectral resolution and the relative entropy trace formula

For positive definite matrices the rank-one spectral projections give
resolutions with strictly positive eigenvalues. Their pairwise trace
products recover the squared overlaps in the relative entropy.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real LocalFit
open scoped ComplexOrder BigOperators
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℂ}

/-- Outer product of column `i` with its adjoint. -/
def colProj (U : Matrix I I ℂ) (i : I) : Matrix I I ℂ :=
  Matrix.of fun a b => U a i * star (U b i)

/-- Rank-one resolution using the same eigenbasis as `LocalFit.relative`. -/
def spectral (hp : P.PosDef) : Resolution P where
  val := eigen hp.posSemidef
  proj := colProj (basis hp.posSemidef).val
  pos := fun i => hp.eigenvalues_pos i
  herm := by
    intro i
    ext a b
    simp only [colProj, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
  total := by
    let U := (basis hp.posSemidef).val
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    ext a b
    rw [Matrix.sum_apply]
    change (U * Uᴴ) a b = (1 : Matrix I I ℂ) a b
    rw [hu]
  eig := by
    intro i
    ext a b
    have he := congrArg (fun M : Matrix I I ℂ => M a i) (eigen_right hp.posSemidef)
    rw [Matrix.mul_diagonal] at he
    simp only [Matrix.mul_apply, Matrix.smul_apply, colProj, Matrix.of_apply,
      ← mul_assoc, ← sum_mul, Complex.real_smul]
    rw [← Matrix.mul_apply, he]
    ring

theorem spectral_overlap (hq : Q.PosDef) (hp : P.PosDef) (i j : I) :
    ((spectral hp).proj i * (spectral hq).proj j).trace.re =
      ‖overlap hq.posSemidef hp.posSemidef j i‖ ^ 2 := by
  let U := (basis hp.posSemidef).val
  let V := (basis hq.posSemidef).val
  have h : (colProj U i * colProj V j).trace =
      (Vᴴ * U) j i * star ((Vᴴ * U) j i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, colProj,
      Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  change (colProj U i * colProj V j).trace.re = ‖(Vᴴ * U) j i‖ ^ 2
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem relative_spectral (hq : Q.PosDef) (hp : P.PosDef) :
    relative hq.posSemidef hp.posSemidef =
      (∑ i, ∑ j, (Real.log ((spectral hp).val i) - Real.log ((spectral hq).val j)) *
        (P * (spectral hp).proj i * (spectral hq).proj j).trace.re) +
        Q.trace.re - P.trace.re := by
  rw [LocalFit.relative]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(spectral hp).eig, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, spectral_overlap hq hp i j]
  simp only [spectral]
  ring

end
end Collision.CubeRoot.Kernel
