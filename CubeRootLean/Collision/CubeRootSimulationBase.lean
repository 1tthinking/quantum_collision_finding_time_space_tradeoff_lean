module

public import Collision.CubeRootXorInterval
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Registers for a simulation by XOR queries

The expanded space keeps the old basis, a live address, and a binary
answer register. Packing at a basis-dependent address is an isometry.
Reading back the packed coordinates is a contraction.
-/

@[expose] public section
namespace Collision.CubeRoot.Simulation
open Finset
open scoped BigOperators
noncomputable section

abbrev Register (N d : ℕ) := Fin N × BitVec (Nat.clog 2 N) × Fin d

def big (N d : ℕ) := Fintype.card (Register N d)

def registerEquiv (N d : ℕ) : Register N d ≃ Fin (big N d) := Fintype.equivFin _

theorem big_eq (N d : ℕ) : big N d = N * (2^(Nat.clog 2 N) * d) := by
  let e : BitVec (Nat.clog 2 N) ≃ Fin (2 ^ Nat.clog 2 N) :=
    ⟨BitVec.toFin, BitVec.ofFin, by intro x; simp, by intro x; simp⟩
  simp only [big, Register, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr e]

theorem big_ge {N : ℕ} (hn : 2 ≤ N) (d : ℕ) : d ≤ big N d := by
  rw [big_eq]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ Nat.clog 2 N)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem big_space {N d S : ℕ} (_hn : 2 ≤ N) (hN : N ≤ 2^S) (hd : d ≤ 2^S) :
    big N d ≤ 2^(4*S) := by
  rw [big_eq]
  have hw : 2 ^ Nat.clog 2 N ≤ 2^S :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow hN)
  calc
    _ ≤ 2^S * (2^S * 2^S) := Nat.mul_le_mul hN (Nat.mul_le_mul hw hd)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_le {N : ℕ} (hn : 2 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2*N := by
  have h : 0 < Nat.clog 2 N := Nat.clog_pos (by decide) hn
  have h' := Nat.pow_pred_clog_lt_self 2 (x := N) hn
  calc
    _ = 2 * 2 ^ (Nat.clog 2 N - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]
    _ ≤ 2 * N := Nat.mul_le_mul_left _ h'.le

variable {N d : ℕ}

/-- Write the indicated address and initialize the answer to zero. -/
def put (a : Fin d → Fin N) : (Fin d → ℂ) →ₗ[ℂ] (Fin (big N d) → ℂ) where
  toFun v i :=
    let r := (registerEquiv N d).symm i
    if r.1 = a r.2.2 ∧ r.2.1 = 0 then v r.2.2 else 0
  map_add' v w := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c v := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

def get (a : Fin d → Fin N) : (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun w q := w (registerEquiv N d (a q, 0, q))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem put_apply (a : Fin d → Fin N) (v : Fin d → ℂ) (q : Fin d) :
    put a v (registerEquiv N d (a q, 0, q)) = v q := by simp [put]

theorem get_put (a : Fin d → Fin N) (v : Fin d → ℂ) : get a (put a v) = v :=
  funext (put_apply a v)

theorem put_mass (a : Fin d → Fin N) (v : Fin d → ℂ) : mass (put a v) = mass v := by
  rw [mass, ← (registerEquiv N d).sum_comp (fun q => ‖put a v q‖ ^ 2)]
  simp only [Register, Fintype.sum_prod_type, put, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply]
  conv_lhs => rw [sum_comm]
  conv_lhs => enter [2, z]; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp [ite_and, apply_ite norm, ite_pow]

theorem get_mass (a : Fin d → Fin N) (w : Fin (big N d) → ℂ) : mass (get a w) ≤ mass w := by
  let e : Fin d ↪ Fin (big N d) := ⟨fun q => registerEquiv N d (a q,0,q), by
    intro i j h
    exact congrArg (fun r : Register N d => r.2.2) ((registerEquiv N d).injective h)⟩
  exact sum_le_sum_of_injOn e e.injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

variable (N d : ℕ) [NeZero N]

def pack : (Fin d → ℂ) →ₗ[ℂ] (Fin (big N d) → ℂ) := put (fun _ => 0)
def unpack : (Fin (big N d) → ℂ) →ₗ[ℂ] (Fin d → ℂ) := get (fun _ => 0)

theorem unpack_pack (v : Fin d → ℂ) : unpack N d (pack N d v) = v :=
  get_put _ _

theorem pack_mass (v : Fin d → ℂ) : mass (pack N d v) = mass v :=
  put_mass _ _

theorem unpack_mass (w : Fin (big N d) → ℂ) : mass (unpack N d w) ≤ mass w :=
  get_mass _ _

end
end Collision.CubeRoot.Simulation
