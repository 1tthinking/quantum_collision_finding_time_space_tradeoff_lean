module

public import Collision.CubeRootKernelCross
public import Collision.CubeRootLocalPinch
import Mathlib.Tactic

/-! # Spectral data for the two sides of the kernel estimate

Only eigenvalues with different values need orthogonal components.
This allows pinching an eigenbasis inside a degenerate eigenspace.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S s : Matrix I I ℂ}

structure Resolution (P : Matrix I I ℂ) where
  val : I → ℝ
  proj : I → Matrix I I ℂ
  pos : ∀ i, 0 < val i
  herm : ∀ i, (proj i)ᴴ = proj i
  total : ∑ i, proj i = 1
  eig : ∀ i, P * proj i = val i • proj i

def ratio (F : Resolution S) (E : Resolution s) (i : I × I) :=
  √(F.val i.2) / √(E.val i.1)

def op (F : Resolution S) (E : Resolution s) (i : I × I) := E.proj i.1 * F.proj i.2

omit [DecidableEq I] in
def dg {ι : Type} (P : Matrix I I ℂ) (A B : ι → Matrix I I ℂ) (i j : ι) :=
  (P * (A i)ᴴ * B j).trace.re

omit [DecidableEq I] in
def lg {ι : Type} (p : Matrix I I ℂ) (x y : ι → ℝ) (A B : ι → Matrix I I ℂ) (i j : ι) :=
  x i * y j * (p * A i * (B j)ᴴ).trace.re

theorem Resolution.decomp (F : Resolution S) : ∑ i, F.val i • F.proj i = S := by
  simp_rw [← F.eig, ← Matrix.mul_sum, F.total, Matrix.mul_one]

theorem Resolution.selfAdj (F : Resolution S) : Sᴴ = S := by
  have h := congrArg Matrix.conjTranspose F.decomp
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, F.herm] at h
  exact h.symm.trans F.decomp

theorem Resolution.right (F : Resolution S) (i : I) : F.proj i * S = F.val i • F.proj i := by
  simpa only [conjTranspose_mul, F.herm, F.selfAdj, conjTranspose_smul, star_trivial]
    using congrArg Matrix.conjTranspose (F.eig i)

theorem Resolution.orth (F : Resolution S) {i j : I} (h : F.val i ≠ F.val j) :
    F.proj i * F.proj j = 0 := by
  have he : (F.val i - F.val j) • (F.proj i * F.proj j) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← F.right, ← F.eig,
      Matrix.mul_assoc, sub_self]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)

theorem ratio_pos (F : Resolution S) (E : Resolution s) (i : I × I) : 0 < ratio F E i :=
  div_pos (Real.sqrt_pos.mpr (F.pos _)) (Real.sqrt_pos.mpr (E.pos _))

theorem op_sum (F : Resolution S) (E : Resolution s) : ∑ i, op F E i = 1 := by
  simp only [Fintype.sum_prod_type, op, ← Matrix.mul_sum, F.total, Matrix.mul_one, E.total]

end
end Collision.CubeRoot.Kernel
