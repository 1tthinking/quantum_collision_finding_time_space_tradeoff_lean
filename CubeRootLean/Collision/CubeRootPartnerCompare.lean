module

public import Collision.CubeRootMidpoint
import Mathlib.Tactic

/-! # Moving the square root through a partner change

This proves the two comparisons in Step 1 of the simultaneous partner
argument before applying the outer unitary rotations. The same discrepancy
is used first on the right and then by taking its adjoint. The estimates
hold on the support, without an invertibility requirement.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type} [Fintype I]

/-- Here `A`, `M` and `C` are square roots of the partner, midpoint and
input states, respectively. The factor `N` is the inverse of `M` on its
support applied to `C`. -/
structure PartnerRoots (A M C U : Matrix I I ℂ) : Prop where
  hermitian : Aᴴ = A
  middle : Mᴴ = M
  change : U * M = A - M
  cap : ∀ x, mass (U *ᵥ x) ≤ 9 * mass x
  factor : ∃ N : Matrix I I ℂ, M * N = C ∧ ∀ x, mass (Nᴴ *ᵥ x) ≤ 2 * mass x

variable {A M C U a m c V : Matrix I I ℂ}

/-- The data used in both comparisons come from the same support
inverse as the single-partner energy estimate. -/
theorem partner_roots [DecidableEq I] {P Q W : Matrix I I ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hW : Wᴴ = W) (hcomm : CFC.sqrt (coinMiddle P Q) * W = W * CFC.sqrt (coinMiddle P Q))
    (hinv : CFC.sqrt (coinMiddle P Q) * W * CFC.sqrt (coinMiddle P Q) =
      CFC.sqrt (coinMiddle P Q)) :
    PartnerRoots (CFC.sqrt Q) (CFC.sqrt (coinMiddle P Q)) (CFC.sqrt P)
      (midpointChange Q W) := by
  let M := coinMiddle P Q
  have hm : M.PosSemidef := coinMiddle_psd hP hQ
  have hp : P ≤ M + M := (le_add_of_nonneg_right hQ.nonneg).trans_eq (coinMiddle_twice P Q).symm
  have hq : Q ≤ M + M := (le_add_of_nonneg_left hP.nonneg).trans_eq (coinMiddle_twice P Q).symm
  have hA : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hC : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hM : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg _).isSelfAdjoint
  refine ⟨hA, hM, ?_, (midpoint_explicit hP hQ hW hcomm hinv).1, W * CFC.sqrt P, ?_, ?_⟩
  · have he := congrArg Matrix.conjTranspose (midpoint_support hQ hm hq hinv)
    rw [conjTranspose_mul, conjTranspose_mul, hW, hA, hM, ← Matrix.mul_assoc] at he
    rw [midpointChange, Matrix.sub_mul, Matrix.one_mul, he]
  · rw [← Matrix.mul_assoc]
    exact midpoint_support hP hm hp hinv
  · have hle := support_le_one hM hW hcomm hinv
    rw [CFC.sqrt_mul_sqrt_self _ hm.nonneg] at hle
    intro x
    rw [conjTranspose_mul, hC, hW]
    exact midpoint_mass hP hp hW hle x

namespace PartnerRoots

theorem adjoint (hU : PartnerRoots A M C U) : M * Uᴴ = U * M := by
  have he := congrArg Matrix.conjTranspose hU.change
  rw [conjTranspose_mul, conjTranspose_sub, hU.hermitian, hU.middle] at he
  exact he.trans hU.change.symm

theorem transfer (hU : PartnerRoots A M C U) (B : Matrix I I ℂ) :
    hs (B * C) ≤ 2 * hs (B * M) := by
  obtain ⟨N, he, hn⟩ := hU.factor
  rw [← he, ← Matrix.mul_assoc]
  exact Resolvent.hs_right hn _

variable {DA DM DR LA LM LR : Matrix I I ℂ}

/-- Subtract the square-root identities for the partner and midpoint.
The discrepancy is exactly the difference of two weighted errors. -/
theorem discrepancy (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    (hA : DA * A = a * LAᴴ) (hM : DM * M = m * LMᴴ) :
    (V * DM - DM * U) * M = (DA - DM) * A - ((LA - LM) * a)ᴴ := by
  rw [Matrix.sub_mul, Matrix.mul_assoc V, hM, ← Matrix.mul_assoc V, hV.change,
    Matrix.mul_assoc DM U, hU.change, Matrix.mul_sub, hM, Matrix.sub_mul,
    Matrix.sub_mul, hA, conjTranspose_mul, conjTranspose_sub, hV.hermitian,
    Matrix.mul_sub]
  abel

/-- Reading the same discrepancy in reverse gives the second estimate. -/
theorem reverse (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    (hM : DM * M = m * LMᴴ) :
    ((V * DM - DM * U) * M)ᴴ = (LM * V - U * LM) * m := by
  have he := congrArg Matrix.conjTranspose hM
  rw [conjTranspose_mul, conjTranspose_mul, hU.middle, hV.middle,
    conjTranspose_conjTranspose] at he
  rw [conjTranspose_mul, hU.middle, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, he, Matrix.mul_assoc LM,
    hV.adjoint, ← Matrix.mul_assoc M Uᴴ, hU.adjoint, Matrix.mul_assoc U, he,
    Matrix.sub_mul, Matrix.mul_assoc LM, Matrix.mul_assoc U]

theorem forward_bound (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    (DM DR : Matrix I I ℂ) :
    hs (V * DR * C - DM * U * C) ≤
      4 * hs ((V * DM - DM * U) * M) + 18 * hs ((DR - DM) * C) := by
  have he : V * DR * C - DM * U * C =
      (V * DM - DM * U) * C + V * ((DR - DM) * C) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [he]
  apply (hs_add_le _ _).trans
  linarith only [hU.transfer (V * DM - DM * U), Resolvent.hs_left hV.cap ((DR - DM) * C)]

theorem reverse_bound (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    (LM LR : Matrix I I ℂ) :
    hs (LM * V * c - U * LR * c) ≤
      4 * hs ((LM * V - U * LM) * m) + 18 * hs ((LR - LM) * c) := by
  have he : LM * V * c - U * LR * c =
      (LM * V - U * LM) * c - U * ((LR - LM) * c) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [he]
  apply (Resolvent.hs_sub_le _ _).trans
  linarith only [hV.transfer (LM * V - U * LM), Resolvent.hs_left hU.cap ((LR - LM) * c)]

end PartnerRoots

/-- Pointwise form of the two comparisons with the outer unitaries
removed. The two pairs of terms on the right are precisely the two
weighted strip estimates, for the partner and for the input. -/
theorem partner_compare (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    {DA DM LA LM : Matrix I I ℂ} (DR LR : Matrix I I ℂ)
    (hA : DA * A = a * LAᴴ) (hM : DM * M = m * LMᴴ) :
    hs (V * DR * C - DM * U * C) + hs (LM * V * c - U * LR * c) ≤
      16 * (hs ((DA - DM) * A) + hs ((LA - LM) * a)) +
      18 * (hs ((DR - DM) * C) + hs ((LR - LM) * c)) := by
  have he : hs ((V * DM - DM * U) * M) ≤
      2 * (hs ((DA - DM) * A) + hs ((LA - LM) * a)) := by
    rw [hU.discrepancy hV hA hM]
    exact (Resolvent.hs_sub_le _ _).trans_eq (by rw [Resolvent.hs_adj])
  have hr := hU.reverse_bound hV LM LR
  rw [← hU.reverse hV hM, Resolvent.hs_adj] at hr
  linarith only [hU.forward_bound hV DM DR, hr, he]

end
end Collision.CubeRoot
