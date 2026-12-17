module

public import Collision.CubeRootPhase
public import Collision.CubeRootWalsh
import Mathlib.Tactic

/-! # XOR queries with coherent skips

Apply the Walsh transform independently on each response register.
The auxiliary workspace and the address are left unchanged.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
noncomputable section

variable {X Y W : Type} [Fintype X] [Fintype W] [DecidableEq Y] {w m : ℕ}

section
variable [Fintype (BitVec w)]

def responseBasis (U : (BitVec w → ℂ) →ₗ[ℂ] (BitVec w → ℂ)) :
    (X × BitVec w × W → ℂ) →ₗ[ℂ] (X × BitVec w × W → ℂ) where
  toFun v q := U (fun j => v (q.1,j,q.2.2)) q.2.1
  map_add' v u := by
    funext q
    exact congrFun (map_add U (fun j => v (q.1,j,q.2.2)) (fun j => u (q.1,j,q.2.2))) q.2.1
  map_smul' c v := by
    funext q
    exact congrFun (map_smul U c (fun j => v (q.1,j,q.2.2))) q.2.1

theorem responseBasis_mass (U : (BitVec w → ℂ) →ₗ[ℂ] (BitVec w → ℂ))
    (h : ∀ v, mass (U v) = mass v) (v : X × BitVec w × W → ℂ) :
    mass (responseBasis U v) = mass v := by
  simp only [mass, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_comm (f := fun i k => ‖v (x,i,k)‖ ^ 2)]
  exact sum_congr rfl fun k _ => h (fun j => v (x,j,k))

def xorOfTransform (code : Y → BitVec w) (enabled : W → Bool) (hw : 2^w ≤ m)
    (U : (BitVec w → ℂ) →ₗ[ℂ] (BitVec w → ℂ))
    (sign : BitVec w → BitVec w → Bool) (iso : ∀ v, mass (U v) = mass v)
    (diag : ∀ (v : BitVec w → ℂ) (x ν : BitVec w),
      U (fun j => v (j ^^^ x)) ν = (if sign ν x then -1 else 1 : ℂ) * U v ν) :
    PhaseBasis (Query.xor (X := X) code enabled) m where
  encode := responseBasis U
  frequency q := Fin.castLE hw q.2.1.toFin
  negative ν y := sign (BitVec.ofNat w ν.val) (code y)
  iso := responseBasis_mass U iso
  sector := by
    rintro H v ⟨x,z,k⟩ y
    by_cases he : (if enabled k then some (H x) else none) = y
    · cases ek : enabled k <;>
        simp [responseBasis, Query.xor, ek] at he ⊢ <;> simp [he]
    · cases ek : enabled k <;>
        simp [responseBasis, Query.xor, ek] at he ⊢ <;> simp [he] <;> exact congrFun (map_zero U) z
  diagonal := by
    rintro H v ⟨x,z,k⟩
    cases ek : enabled k
    · simp [responseBasis, shiftAt, Query.perm, Query.xor, ek]
    · simpa [responseBasis, shiftAt, Query.perm, Query.xor, ek] using!
        diag (fun j => v (x,j,k)) (code (H x)) z

end

/-- The paper's XOR query, including coherent skips. For a minimal-width
response register one can take m = 2N. -/
def xorBasis (code : Y → BitVec w) (enabled : W → Bool) (hw : 2^w ≤ m) :
    PhaseBasis (Query.xor (X := X) code enabled) m :=
  xorOfTransform code enabled hw (walsh w) walshSign walsh_mass walsh_shift

/-- The same sign representation for the reindexed queries of an Algorithm. -/
def xorBasisFin {d : ℕ} (code : Y → BitVec w) (enabled : W → Bool)
    (e : (X × BitVec w × W) ≃ Fin d) (hw : 2^w ≤ m) :
    PhaseBasis ((Query.xor code enabled).reindex e) m :=
  (xorBasis code enabled hw).reindex e

end
end Collision.CubeRoot
