module

public import Collision.CubeRootRelative
public import Collision.CubeRootPinching
import Mathlib.Tactic

/-! # Support of relative entropy under pinching

Kernel inclusion is a sufficient condition for spectral support. It is
preserved by pinching into sectors and holds for work Gram matrices when
the second message is obtained by mixing the columns of the first.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix
open scoped ComplexOrder BigOperators
noncomputable section

variable {I L J K : Type} [Fintype I] [DecidableEq I]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef)

/-- Kernel inclusion implies that every nonzero mode of P is orthogonal
to every zero mode of Q. -/
theorem supported_of_ker (hs : ∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0) : supported hq hp := by
  intro i j hi
  let x := (basis hq).val.col i
  let y := (basis hp).val.col j
  have hx : Q *ᵥ x = 0 := by
    unfold x
    rw [← col_mul_eq_mulVec_col, eigen_right hq]
    funext k
    simp [Matrix.col, Matrix.mul_diagonal, hi]
  have hx' := hs x hx
  have hz : star x ⬝ᵥ (P *ᵥ y) = 0 := by
    have he : star x ᵥ* P = 0 := by
      have ha := congrArg star hx'
      rwa [star_mulVec, hp.isHermitian.eq, star_zero] at ha
    rw [dotProduct_mulVec, he, zero_dotProduct]
  change (star (basis hq).val * (P * (basis hp).val)) i j = 0 at hz
  rw [eigen_right hp, ← Matrix.mul_assoc, Matrix.mul_diagonal] at hz
  rcases mul_eq_zero.mp hz with he | he
  · exact Or.inr he
  · exact Or.inl (Complex.ofReal_eq_zero.mp he)

variable [DecidableEq K]

omit [DecidableEq I] in
private theorem restrict_row (g : I → K) (A : Matrix I I ℂ) (x : I → ℂ) (i : I) (k : K)
    (hi : g i = k) : (A *ᵥ (fun j => if g j = k then x j else 0)) i = (pinch g A *ᵥ x) i := by
  subst k
  simp only [mulVec, dotProduct, pinch, of_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : g j = g i
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq I] in
include hq in
/-- In a zero direction of a pinched positive matrix, the restriction to
each block is a zero direction of the original matrix. -/
theorem ker_pinch (hs : ∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0)
    (g : I → K) (x : I → ℂ) (hx : pinch g Q *ᵥ x = 0) : pinch g P *ᵥ x = 0 := by
  funext i
  let y : I → ℂ := fun j => if g j = g i then x j else 0
  have hy : Q *ᵥ y = 0 := by
    apply hq.dotProduct_mulVec_zero_iff.mp
    refine sum_eq_zero fun j _ => ?_
    by_cases h : g j = g i
    · have he : (Q *ᵥ y) j = 0 := (restrict_row g Q x j (g i) h).trans (congrFun hx j)
      rw [he, mul_zero]
    · simp [y, h]
  exact (restrict_row g P x i (g i) rfl).symm.trans (congrFun (hs y hy) i)

variable [Fintype K]

theorem supported_pinch_of_ker (hs : ∀ x, Q *ᵥ x = 0 → P *ᵥ x = 0)
    (g : I → K) : supported (pinch_pos g hq) (pinch_pos g hp) :=
  supported_of_ker (pinch_pos g hq) (pinch_pos g hp) (ker_pinch hq hs g)

variable [Fintype L] [Fintype J]

omit [DecidableEq I] in
theorem ker_right (X : Matrix I L ℂ) (R : Matrix L J ℂ) (x : I → ℂ)
    (hx : (X * Xᴴ) *ᵥ x = 0) : (X * R * (X * R)ᴴ) *ᵥ x = 0 := by
  rw [self_mul_conjTranspose_mulVec_eq_zero] at hx ⊢
  rw [conjTranspose_mul, ← mulVec_mulVec, hx, mulVec_zero]

theorem supported_right (X : Matrix I L ℂ) (R : Matrix L J ℂ) :
    supported (posSemidef_self_mul_conjTranspose X)
      (posSemidef_self_mul_conjTranspose (X * R)) :=
  supported_of_ker _ _ (ker_right X R)

theorem supported_pinch_right (X : Matrix I L ℂ) (R : Matrix L J ℂ) (g : I → K) :
    supported (pinch_pos g (posSemidef_self_mul_conjTranspose X))
      (pinch_pos g (posSemidef_self_mul_conjTranspose (X * R))) :=
  supported_pinch_of_ker (posSemidef_self_mul_conjTranspose X)
    (posSemidef_self_mul_conjTranspose (X * R)) (ker_right X R) g

end
end Collision.CubeRoot.LocalFit
