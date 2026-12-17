module

public import Collision.CubeRootKernelPinching
import Mathlib.Tactic

/-! # Moving square roots across a spectral resolution

The eigenvalue equations determine the action of the positive square
root on each part of the resolution, including parts formed by pinching
a repeated eigenspace. The ratio in the second operator family therefore
transfers the square root componentwise for arbitrary real coefficients.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B β : Type} [Fintype I] [DecidableEq I] {P p : Matrix I I ℂ}

theorem Resolution.posSemidef (F : Resolution P) : P.PosSemidef := by
  let W := ∑ i, √(F.val i) • F.proj i
  have hw : Wᴴ = W := by
    simp only [W, conjTranspose_sum, conjTranspose_smul, star_trivial, F.herm]
  have he : W * Wᴴ = P := by
    rw [hw]
    calc
      W * W = ∑ i, ∑ j, F.val i • (F.proj i * F.proj j) := by
        unfold W
        rw [Matrix.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        by_cases h : F.val i = F.val j
        · rw [← h, Real.mul_self_sqrt (F.pos i).le]
        · rw [F.orth h, smul_zero, smul_zero]
      _ = P := by
        simp only [← Finset.smul_sum, ← Matrix.mul_sum, F.total, Matrix.mul_one, F.decomp]
  exact he ▸ posSemidef_self_mul_conjTranspose W

/-- The identity follows by cancelling the strictly positive matrix
`√P + √λ I`, so it requires no idempotence of the individual parts. -/
theorem Resolution.sqrt_eig (F : Resolution P) (i : I) :
    CFC.sqrt P * F.proj i = √(F.val i) • F.proj i := by
  have h : (CFC.sqrt P + √(F.val i) • (1 : Matrix I I ℂ)).PosDef :=
    PosDef.posSemidef_add (CFC.sqrt_nonneg P).posSemidef
      (PosDef.one.smul (Real.sqrt_pos.mpr (F.pos i)))
  apply h.isUnit.mul_right_inj.mp
  rw [Matrix.add_mul, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ F.posSemidef.nonneg,
    F.eig, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt (F.pos i).le, add_comm]

theorem Resolution.sqrt_right (F : Resolution P) (i : I) :
    F.proj i * CFC.sqrt P = √(F.val i) • F.proj i := by
  have hs : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).isSelfAdjoint
  simpa only [conjTranspose_mul, F.herm, hs, conjTranspose_smul, star_trivial]
    using congrArg Matrix.conjTranspose (F.sqrt_eig i)

theorem op_shift (F : Resolution P) (E : Resolution p) (i : I × I) :
    op F E i * CFC.sqrt P = CFC.sqrt p * (ratio F E i • op F E i) := by
  rw [op, Matrix.mul_assoc, F.sqrt_right, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, E.sqrt_eig, Matrix.smul_mul, smul_smul, ratio,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (E.pos i.1)).ne']

theorem expand_slice {ι J L : Type} [Fintype ι] (v : ι → β → ℝ)
    (A : ι → Matrix J L ℂ) (b : β) :
    (expand v A).submatrix (fun i => (b,i)) id = ∑ a, v a b • A a := by
  ext i j
  simp only [Matrix.submatrix_apply, expand, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul, id_eq]

variable [Fintype B] [DecidableEq B] (s : I → B)

/-- Each feature of the first expansion applied to the unpinched root
equals the corresponding adjoint applied after the pinched root. -/
theorem Dmap_shift (hp : P.PosDef) (v : I × I → β → ℝ) (b : β) :
    (Dmap s hp v).submatrix (fun i => (b,i)) id * CFC.sqrt P =
      CFC.sqrt (pinch s P) * ((Lmap s hp v).submatrix (fun i => (b,i)) id)ᴴ := by
  rw [Dmap, Lmap, expand_slice, expand_slice, conjTranspose_sum,
    Matrix.sum_mul, Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
    conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun A : Matrix I I ℂ => v i b • A)
    (op_shift (spectral hp) (sectorResolution s hp) i)

end
end Collision.CubeRoot.Kernel
