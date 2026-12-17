module

public import Collision.CubeRootSimulationBase
import Mathlib.Tactic

/-! # Simulating one address-preserving permutation query

A disabled slot permits preparation of the old basis-dependent address.
The next slot loads the table value. A fixed, answer-controlled permutation
implements the original shift and preserves the address. A final XOR then
clears the answer, so extracting the prepared coordinates recovers the
old query exactly. A skipped query uses a dummy address and the identity
shift.
-/

@[expose] public section
namespace Collision.CubeRoot.Simulation
open Finset
open scoped BigOperators
noncomputable section

variable {N d : ℕ}

private def code (y : Fin N) : BitVec (Nat.clog 2 N) :=
  BitVec.ofFin (Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) N) y)

private def slot (N d : ℕ) (on : Bool) : Query (Fin N) (Fin N) (Fin (big N d)) :=
  (Query.xor code (fun _ : Fin d => on)).reindex (registerEquiv N d)

private theorem slot_xor (hn : 2 ≤ N) (on : Bool) : XorSlot (slot N d on) :=
  ⟨_, _, code, (fun _ : Fin d => on), registerEquiv N d, width_le hn, rfl⟩

private theorem disabled (H : Fin N → Fin N) (q : Fin (big N d)) :
    ((slot N d false).perm H).symm q = q := by
  simp [slot, Query.perm, Query.reindex, Query.xor]

private theorem enabled (H : Fin N → Fin N) (x : Fin N)
    (z : BitVec (Nat.clog 2 N)) (q : Fin d) :
    ((slot N d true).perm H).symm (registerEquiv N d (x,z,q)) =
      registerEquiv N d (x,z ^^^ code (H x),q) := by
  simp [slot, Query.perm, Query.reindex, Query.xor]

variable [NeZero N] (O : Query (Fin N) (Fin N) (Fin d))

private def decode (z : BitVec (Nat.clog 2 N)) := Fin.ofNat N z.toNat

private theorem decode_code (y : Fin N) : decode (N := N) (code y) = y := by
  apply Fin.ext
  simp [decode, code]

private def addr (q : Fin d) := (O.address q).getD 0

private theorem same (H : Fin N → Fin N) (q : Fin d) :
    addr O ((O.perm H).symm q) = addr O q := by simp [addr]

private theorem constant (H : Fin N → Fin N) (q : Fin d) :
    (O.perm (fun _ => H (addr O q))).symm q = (O.perm H).symm q := by
  cases h : O.address q <;> simp [addr, Query.perm, h]

private def controlled :
    (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin (big N d) → ℂ) where
  toFun v i :=
    let r := (registerEquiv N d).symm i
    v (registerEquiv N d (r.1,r.2.1,(O.perm (fun _ => decode (N := N) r.2.1)).symm r.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem controlled_apply (v : Fin (big N d) → ℂ) (x : Fin N)
    (z : BitVec (Nat.clog 2 N)) (q : Fin d) :
    controlled O v (registerEquiv N d (x,z,q)) =
      v (registerEquiv N d (x,z,(O.perm (fun _ => decode (N := N) z)).symm q)) := by
  simp [controlled]

private theorem controlled_mass (v : Fin (big N d) → ℂ) :
    mass (controlled O v) = mass v := by
  rw [mass, mass, ← (registerEquiv N d).sum_comp (fun q => ‖controlled O v q‖ ^ 2),
    ← (registerEquiv N d).sum_comp (fun q => ‖v q‖ ^ 2)]
  simp only [Register, Fintype.sum_prod_type, controlled_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  exact (O.perm (fun _ => decode (N := N) z)).symm.sum_comp
    (fun q => ‖v (registerEquiv N d (x,z,q))‖ ^ 2)

private def prepare : (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin (big N d) → ℂ) :=
  (put (addr O)).comp (unpack N d)

private theorem prepare_mass (v : Fin (big N d) → ℂ) : mass (prepare O v) ≤ mass v := by
  rw [prepare, LinearMap.comp_apply, put_mass]
  exact unpack_mass _ _ _

theorem gadget (hn : 2 ≤ N) (O : Query (Fin N) (Fin N) (Fin d)) :
    ∃ O₁ O₂ O₃ : Query (Fin N) (Fin N) (Fin (big N d)),
    ∃ A B : (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin (big N d) → ℂ),
    ∃ C : (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin d → ℂ),
      XorSlot O₁ ∧ XorSlot O₂ ∧ XorSlot O₃ ∧
      (∀ v, mass (A v) ≤ mass v) ∧ (∀ v, mass (B v) ≤ mass v) ∧
      (∀ v, mass (C v) ≤ mass v) ∧ ∀ (v : Fin d → ℂ) (H : Fin N → Fin N),
      C (fun q => B (fun q => A (fun q => pack N d v ((O₁.perm H).symm q))
        ((O₂.perm H).symm q)) ((O₃.perm H).symm q)) = fun q => v ((O.perm H).symm q) := by
  refine ⟨slot N d false, slot N d true, slot N d true, prepare O, controlled O,
    get (addr O), slot_xor hn _, slot_xor hn _, slot_xor hn _, prepare_mass O,
    fun v => (controlled_mass O v).le, get_mass _, ?_⟩
  intro v H
  simp only [disabled, prepare, LinearMap.comp_apply, unpack_pack]
  funext q
  have hz (x : BitVec (Nat.clog 2 N)) : (0 : BitVec (Nat.clog 2 N)) ^^^ x = x :=
    BitVec.zero_xor
  simp only [get, LinearMap.coe_mk, AddHom.coe_mk, enabled, hz,
    controlled_apply, decode_code, constant, BitVec.xor_self]
  rw [← same O H q]
  exact put_apply _ _ _

end
end Collision.CubeRoot.Simulation
