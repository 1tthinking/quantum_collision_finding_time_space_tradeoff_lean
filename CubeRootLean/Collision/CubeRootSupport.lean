module

public import Collision.CubeRootChanges
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Inverting on the support and factoring rectangular messages

All inverses used for the polar factor are zero on the kernel. No full
rank assumption is imposed on a message or on its work state.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]

/-- Spectral inverse of a Hermitian matrix, with zero reciprocal at zero. -/
theorem support_inverse {C : Matrix I I ℂ} (hC : Cᴴ = C) :
    ∃ W : Matrix I I ℂ, Wᴴ = W ∧ C * W = W * C ∧ C * W * C = C := by
  have hc : C.IsHermitian := hC
  let f := Unitary.conjStarAlgAut ℂ _ hc.eigenvectorUnitary
  let d : I → ℂ := fun i => hc.eigenvalues i
  have hd : C = f (diagonal d) := hc.spectral_theorem
  let e : I → ℂ := fun i => (d i)⁻¹
  refine ⟨f (diagonal e), ?_, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, ← map_star]
    apply congrArg f
    ext i j
    by_cases hij : i = j
    · simp [hij, e, d]
    · simp [Matrix.star_apply, hij, Ne.symm hij]
  · rw [hd, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg (fun z => f (diagonal z)) (funext fun i => mul_comm _ _)
  · rw [hd, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    apply congrArg (fun z => f (diagonal z))
    funext i
    exact mul_inv_mul_cancel (d i)

/-- The support projection is bounded by the identity. -/
theorem support_le_one {C W : Matrix I I ℂ} (hC : Cᴴ = C) (hW : Wᴴ = W)
    (hcomm : C * W = W * C) (hcw : C * W * C = C) : W * (C * C) * Wᴴ ≤ 1 := by
  have hh : (W * C)ᴴ = W * C := by rw [conjTranspose_mul, hC, hW, hcomm]
  have hs : W * C * (W * C) = W * C := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hcw]
  have he : W * (C * C) * Wᴴ = W * C := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (W * C), hW, hcomm, hs]
  have hp : (1 - W * C) * (1 - W * C)ᴴ = 1 - W * C := by
    rw [conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hs, sub_self, sub_zero]
  rw [he, ← sub_nonneg]
  exact (posSemidef_self_mul_conjTranspose (1 - W * C)).nonneg.trans_eq hp

omit [DecidableEq I] in
private theorem dot_mass (x : I → ℂ) : (star x ⬝ᵥ x).re = mass x := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, mass]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem adjoint_contraction (P : Matrix I L ℂ) (h : P * Pᴴ * P = P)
    (x : I → ℂ) : mass (Pᴴ *ᵥ x) ≤ mass x := by
  have hp : (1 - P * Pᴴ).PosSemidef := by
    have he : (1 - P * Pᴴ) * (1 - P * Pᴴ)ᴴ = 1 - P * Pᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc (P * Pᴴ), h, sub_self, sub_zero]
    exact he ▸ posSemidef_self_mul_conjTranspose (1 - P * Pᴴ)
  have hq := (hp.dotProduct_mulVec_nonneg x).1
  have he : star x ⬝ᵥ (P *ᵥ (Pᴴ *ᵥ x)) = star (Pᴴ *ᵥ x) ⬝ᵥ (Pᴴ *ᵥ x) := by
    rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, he,
    Complex.sub_re, dot_mass, dot_mass, Complex.zero_re] at hq
  exact sub_nonneg.mp hq

/-- Polar factor with both reconstruction identities. Multiplying by P on
the right contracts squared Hilbert-Schmidt mass, even for singular X. -/
theorem polar_factor (X : Matrix I L ℂ) :
    let C := CFC.sqrt (X * Xᴴ)
    ∃ P : Matrix I L ℂ, X = C * P ∧ C = X * Pᴴ ∧ ∀ x, mass (Pᴴ *ᵥ x) ≤ mass x := by
  let C := CFC.sqrt (X * Xᴴ)
  have hC : Cᴴ = C := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hs : C * C = X * Xᴴ :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  obtain ⟨W,hw,hcomm,hcw⟩ := support_inverse hC
  let P := W * X
  have hl : C * W * X = X := by
    have hz : (C * W - 1) * (X * Xᴴ) = 0 := by
      rw [← hs, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (C * W), hcw, sub_self]
    have hx := (Matrix.mul_self_mul_conjTranspose_eq_zero X _).mp hz
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hx
  have hx : X = C * P := by unfold P; rw [← Matrix.mul_assoc, hl]
  have hr : C = X * Pᴴ := by
    unfold P
    rw [conjTranspose_mul, hw, ← Matrix.mul_assoc, ← hs, Matrix.mul_assoc,
      hcomm, ← Matrix.mul_assoc, hcw]
  have hp : P * Pᴴ * P = P := by
    change W * X * Pᴴ * P = P
    rw [Matrix.mul_assoc W X, ← hr, Matrix.mul_assoc, ← hx]
  exact ⟨P,hx,hr,adjoint_contraction P hp⟩

end
end Collision.CubeRoot
