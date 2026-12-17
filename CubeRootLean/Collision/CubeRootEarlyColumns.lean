module

public import Collision.CubeRootPhysicalRecord
import Mathlib.Tactic

/-! # Old-record multipliers on ordinary history columns

An operator on the ordinary histories extends by zero on all failure
columns. Multiplication then discards the failure row of the physical
input. Both costs on the ordinary columns are exactly preserved.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset
open scoped BigOperators Classical
noncomputable section

variable {N d k b t : ℕ}

abbrev PlainMessage (N d k t b : ℕ) := Matrix (WorkRow d k b) (Index N k t) ℂ
abbrev PlainMultiplier (N k t : ℕ) := Matrix (Index N k t) (Index N k t) ℂ

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (z : Draw N)

def plainX : PlainMessage N d k t b :=
  Matrix.of fun r a => X L D init P z (some r) (a.1,some a.2)

def plainTarget (i : Fin N) : PlainMessage N d k t b :=
  Matrix.of fun r a => target L D init P z i (some r) (a.1,some a.2)

def plainWrong (i : Fin N) (l : Label N b) (a : Index N k t) :=
  wrong D P z i l (a.1,some a.2)

def plainSector (r : WorkRow d k b) := sectorAt D P z.1 (some r)

def extendMessage (A : PlainMessage N d k t b) : Message N d k t b :=
  Matrix.of fun r a => match r, a.2 with
  | some i, some h => A i (a.1,h)
  | _, _ => 0

def extendMultiplier (R : PlainMultiplier N k t) : Multiplier N k t :=
  Matrix.of fun a c => match a.2, c.2 with
  | some h, some l => R (a.1,h) (c.1,l)
  | _, _ => 0

theorem extend_target (i : Fin N) :
    target L D init P z i = extendMessage (plainTarget L D init P z i) := by
  ext r ⟨H,h⟩
  cases r <;> cases h <;> rfl

theorem extend_product (R : PlainMultiplier N k t) :
    X L D init P z * extendMultiplier R =
      extendMessage (plainX L D init P z * R) := by
  ext r ⟨H,h⟩
  cases r <;> cases h <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_option,
      extendMessage, extendMultiplier, plainX, Matrix.of_apply, X,
      physicalColumns_none_some, zero_mul, mul_zero, zero_add, sum_const_zero]

theorem extend_sub (A B : PlainMessage N d k t b) :
    extendMessage A - extendMessage B = extendMessage (A - B) := by
  ext r ⟨H,h⟩
  cases r <;> cases h <;> simp [extendMessage]

theorem extend_tags (i : Fin N) (A : PlainMessage N d k t b) :
    Projectors.P (sectorAt D P z.1) readAddr (wrong D P z) i (extendMessage A) =
      extendMessage (Projectors.P (plainSector D P z) readAddr (plainWrong D P z) i A) := by
  ext r ⟨H,h⟩
  cases r <;> cases h <;> simp [Projectors.P_apply, extendMessage, plainSector, plainWrong]
  rfl

theorem hs_extendMessage (A : PlainMessage N d k t b) : hs (extendMessage A) = hs A := by
  simp only [hs, mass, Fintype.sum_option, Fintype.sum_prod_type, extendMessage,
    Matrix.of_apply, norm_zero, zero_pow (by norm_num : 2 ≠ (0:ℕ)), sum_const_zero, zero_add]

theorem extend_record_cost (i : Fin N) (R : PlainMultiplier N k t) :
    hs (target L D init P z i - X L D init P z * extendMultiplier R) =
      hs (plainTarget L D init P z i - plainX L D init P z * R) := by
  rw [extend_target, extend_product, extend_sub, hs_extendMessage]

theorem extend_tag_cost (i : Fin N) (R : PlainMultiplier N k t) :
    hs (Projectors.P (sectorAt D P z.1) readAddr (wrong D P z) i
      (X L D init P z * extendMultiplier R)) =
    hs (Projectors.P (plainSector D P z) readAddr (plainWrong D P z) i
      (plainX L D init P z * R)) := by
  rw [extend_product, extend_tags, hs_extendMessage]

def ordinary (x : PhysicalCol N k t → ℂ) : Index N k t → ℂ :=
  fun a => x (a.1, some a.2)

theorem ordinary_le (x : PhysicalCol N k t → ℂ) : mass (ordinary x) ≤ mass x := by
  simp only [mass, Fintype.sum_prod_type, Fintype.sum_option, ordinary]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem extend_vecMul (x : PhysicalCol N k t → ℂ) (R : PlainMultiplier N k t) :
    mass (x ᵥ* extendMultiplier R) = mass (ordinary x ᵥ* R) := by
  simp only [mass, Fintype.sum_prod_type, Fintype.sum_option, Matrix.vecMul,
    dotProduct, extendMultiplier, Matrix.of_apply, ordinary, mul_zero, zero_add,
    sum_const_zero, norm_zero, zero_pow (by norm_num : 2 ≠ (0:ℕ))]

variable {R : Fin N → PlainMultiplier N k t} {a : ℝ}

theorem extend_joint (ha : 0 ≤ a) (hr : RightCap R a) :
    RightCap (fun i => extendMultiplier (R i)) a := by
  intro x
  simp only [extend_vecMul]
  exact (hr _).trans (mul_le_mul_of_nonneg_left (ordinary_le x) ha)

theorem extend_single (ha : 0 ≤ a) (hr : SingleCap R a) :
    SingleCap (fun i => extendMultiplier (R i)) a := by
  intro i x
  rw [extend_vecMul]
  exact (hr i _).trans (mul_le_mul_of_nonneg_left (ordinary_le x) ha)

end
end Collision.CubeRoot.Physical
