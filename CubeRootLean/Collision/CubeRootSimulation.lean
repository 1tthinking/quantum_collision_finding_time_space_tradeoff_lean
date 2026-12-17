module

public import Collision.CubeRootSimulationCircuit
public import Collision.CubeRootXorGadget
public import Collision.CubeRootDecoded
import Mathlib.Tactic

/-! # Simulation of arbitrary address-preserving permutation queries

Each query is simulated by a disabled XOR slot and two enabled XOR
slots. The enlarged register fits in four times the original space
budget. All report probabilities are preserved for every oracle.
-/

@[expose] public section
namespace Collision.CubeRoot
open Simulation
noncomputable section

variable {N T S : ℕ}

/-- The simulation preserves the entire reporting distribution. -/
theorem xor_simulation_report {R : Type} [Fintype R]
    (A : Algorithm (Fin N) (Fin N) R T S)
    (hn : 2 ≤ N) (ht : 1 ≤ T) (k₀ : Fin A.branches) :
    ∃ A' : Algorithm (Fin N) (Fin N) R (3*T) (4*S),
      XorCircuit A'.circuit ∧ A'.reportProb = A.reportProb := by
  let _ : NeZero N := ⟨by omega⟩
  have hN : N ≤ 2^S := by simpa only [Fintype.card_fin] using A.card_le_two_pow ht
  exact simulate_report A k₀ (big_ge hn A.dim) (big_space hn hN A.space)
    (pack N A.dim) (unpack N A.dim) (pack_mass N A.dim)
    (unpack_mass N A.dim) (unpack_pack N A.dim) (gadget hn)

/-- A positive-success collision algorithm admits an XOR implementation
with three times the query budget and four times the space budget. -/
theorem xor_simulation (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hn : 2 ≤ N) (ht : 1 ≤ T) (hs : 0 < collisionSuccess A) :
    ∃ A' : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) (3*T) (4*S),
      XorCircuit A'.circuit ∧ collisionSuccess A' = collisionSuccess A := by
  obtain ⟨k₀⟩ := branches_of_success A hs
  obtain ⟨A',hx,hp⟩ := xor_simulation_report A hn ht k₀
  exact ⟨A',hx,congrArg (success id) hp⟩

end
end Collision.CubeRoot
