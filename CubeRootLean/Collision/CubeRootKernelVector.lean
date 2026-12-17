module

public import Collision.CubeRootKernelMoments
public import Collision.CubeRootKernelIsometry
import Mathlib.Tactic

/-! # The moment recurrence for matrix coefficients

Vectorization places every finite feature expansion in a Euclidean
space. Its real inner product is a trace pairing, so the skew identity
for the scalar moment kernel applies to arbitrary matrix coefficients.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix WithLp
open scoped RealInnerProductSpace
noncomputable section

variable {I J ι β : Type} [Fintype I] [Fintype J] [Fintype ι] [Fintype β]

def matrixVec (A : Matrix I J ℂ) : EuclideanSpace ℂ (I × J) :=
  toLp 2 fun p => A p.1 p.2

theorem matrixVec_norm_sq (A : Matrix I J ℂ) : ‖matrixVec A‖^2 = hs A := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

theorem matrixVec_inner (A B : Matrix I J ℂ) :
    ⟪matrixVec A, matrixVec B⟫ = (Aᴴ * B).trace.re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace_mul_comm]
  simp only [matrixVec, ofLp_toLp, Matrix.trace, diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact real_inner_eq_re_inner ℂ (A i j) (B i j)

def expandVec (g : ι → β → ℝ) (D : ι → Matrix I J ℂ) :
    EuclideanSpace ℂ ((β × I) × J) :=
  matrixVec (expand g D)

theorem expandVec_norm_sq (g : ι → β → ℝ) (D : ι → Matrix I J ℂ) :
    ‖expandVec g D‖^2 = hs (expand g D) :=
  matrixVec_norm_sq _

theorem expandVec_inner (g f : ι → β → ℝ) (D E : ι → Matrix I J ℂ) :
    ⟪expandVec g D, expandVec f E⟫ =
      ∑ i, ∑ j, pair (g i) (f j) * ((D i)ᴴ * E j).trace.re := by
  rw [expandVec, expandVec, matrixVec_inner, expand_product]
  simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re,
    smul_eq_mul]

/-- The finite moment realization carries the skew derivative relation
up to any order where both successor moments are available. -/
theorem expandVec_skew {n : ℕ} {x : ι → ℝ} {g : ℕ → ι → β → ℝ}
    (D : ι → Matrix I J ℂ) (hx : ∀ i, 0 < x i)
    (hg : ∀ a b, a ≤ n → b ≤ n → ∀ i j, pair (g a i) (g b j) = w a b (x i) (x j))
    (a b : ℕ) (ha : a < n) (hb : b < n) :
    let v := fun a => expandVec (g a) D
    (a+1/2:ℝ) * ⟪v a, v b⟫ - (a+1:ℝ) * ⟪v (a+1), v b⟫ =
      -((b+1/2:ℝ) * ⟪v a, v b⟫ - (b+1:ℝ) * ⟪v a, v (b+1)⟫) := by
  simp only [expandVec_inner, hg a b ha.le hb.le, hg (a+1) b ha hb.le,
    hg a (b+1) ha.le hb, Finset.mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, w_skew a b (hx i) (hx j)]
  ring

end
end Collision.CubeRoot.Kernel
