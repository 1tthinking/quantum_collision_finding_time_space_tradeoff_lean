module

public import Collision.CubeRootChanges
public import Collision.CubeRootPinching
import Mathlib.Tactic

/-! # Query-sector projections for the two changes of state

The sector label includes the sign tag. Its address is absent on the
remainder. The wrong-tag test may use both the sector and the output
column, whereas the retained-address test uses only the sector.
-/

@[expose] public section
namespace Collision.CubeRoot.Projectors
open Finset Matrix
noncomputable section

variable {I J L A B : Type} [DecidableEq A]
  (g : I → B) (addr : B → Option A) (negative : A → B → L → Bool)

/-- Only hidden addresses other than the retained one contribute.
The wrong-tag test is shared by all rows of a sector. -/
def P (i : A) : Matrix I L ℂ →ₗ[ℂ] Matrix I L ℂ where
  toFun X := Matrix.of fun r ℓ =>
    if addr (g r) ≠ none ∧ addr (g r) ≠ some i ∧ negative i (g r) ℓ = true then X r ℓ else 0
  map_add' := by
    intro X Y
    ext r ℓ
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' := by
    intro c X
    ext r ℓ
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

theorem P_apply (i : A) (X : Matrix I L ℂ) (r : I) (ℓ : L) :
    P g addr negative i X r ℓ =
      if addr (g r) ≠ none ∧ addr (g r) ≠ some i ∧ negative i (g r) ℓ = true then X r ℓ else 0 :=
  rfl

/-- The retained-address projection on the output columns. -/
def Q (i : A) (X : Matrix I L ℂ) : Matrix I L ℂ :=
  Matrix.of fun r ℓ => if addr (g r) = some i then X r ℓ else 0

/-- The same projection on the input columns. -/
abbrev Q' (i : A) (X : Matrix I J ℂ) : Matrix I J ℂ := Q g addr i X

theorem contraction [Fintype I] [Fintype L] (i : A) (X : Matrix I L ℂ) :
    hs (P g addr negative i X) ≤ hs X := by
  unfold hs mass
  refine sum_le_sum fun r _ => sum_le_sum fun ℓ _ => ?_
  rw [P_apply]
  split
  · exact le_rfl
  · simp

/-- A sector-preserving partner map commutes with the column-dependent
wrong-tag test. No right multiplication with that test is assumed. -/
theorem preserve [Fintype I] [DecidableEq B] (i : A) {Z : Matrix I I ℂ}
    (hz : pinch g Z = Z) (X : Matrix I L ℂ) :
    P g addr negative i (Z * X) = Z * P g addr negative i X := by
  ext r ℓ
  rw [P_apply, Matrix.mul_apply, Matrix.mul_apply]
  split
  · rename_i h
    refine sum_congr rfl fun s _ => ?_
    by_cases he : g r = g s
    · rw [P_apply, ← he, ite_eq_left h]
    · have h0 : Z r s = 0 := by rw [← hz]; simp [pinch, he]
      rw [h0, zero_mul, zero_mul]
  · rename_i h
    symm
    refine sum_eq_zero fun s _ => ?_
    by_cases he : g r = g s
    · rw [P_apply, ← he, ite_eq_right h, mul_zero]
    · have h0 : Z r s = 0 := by rw [← hz]; simp [pinch, he]
      rw [h0, zero_mul]

/-- Every row contributes to at most one retained address. -/
theorem disjoint [Fintype I] [Fintype A] [Fintype J] (X : Matrix I J ℂ) :
    ∑ i, hs (Q' g addr i X) ≤ hs X := by
  unfold hs
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  cases he : addr (g r) with
  | none =>
    simp only [Q', Q, mass, Matrix.of_apply, he, reduceCtorEq, ite_false, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | some j =>
    rw [sum_eq_single j]
    · simp [Q', Q, mass, he]
    · intro i _ hij
      simp [Q', Q, mass, he, Ne.symm hij]
    · simp

/-- The retained-address projection depends only on the row and
commutes with every right multiplier, even if the column type changes. -/
theorem commute [Fintype J] (i : A) (X : Matrix I J ℂ) (R : Matrix J L ℂ) :
    Q g addr i (X * R) = Q' g addr i X * R := by
  ext r ℓ
  by_cases he : addr (g r) = some i <;> simp [Q', Q, Matrix.mul_apply, he]

end
end Collision.CubeRoot.Projectors
