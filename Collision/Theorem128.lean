module

public import Collision.TradeoffBlock
public import Collision.SharpHiddenWitness
public import Collision.DiagonalBlockStop
public import Collision.SignedLiftStack
public import Collision.DiagonalBlockUnweighted
import Mathlib.Tactic

/-! # Quantum collision finding with an explicit constant

The input is a uniformly random function from Fin M to Fin N with N ≤ M.
The memory budget includes space for an address and an answer.
The success probability averages over the oracle and the measurement. -/

@[expose] public section
namespace Collision
open Tradeoff Finset
open scoped BigOperators
noncomputable section

variable {M N S T : ℕ}

/-- For a uniform function from M addresses to N labels, the two query
registers require M * N ≤ 2^S. The success bound scales with the range size N. -/
theorem collision_rectangular_128 (hN : 2 ≤ N) (hNM : N ≤ M) (hT : 1 ≤ T)
    (hreg : M * N ≤ 2 ^ S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S) :
    (N : ℝ) * collisionSuccess A ≤ 128 * (S : ℝ) * (T : ℝ) ^ (5/2 : ℝ) := by
  have hs : N^2 ≤ 2^S := by
    rw [sq]
    exact (Nat.mul_le_mul_right N hNM).trans hreg
  let _ : NeZero M := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨e⟩ := A.address_register hT
  let _ : Nonempty (Fin A.dim) := ⟨e 0⟩
  rcases isEmpty_or_nonempty (Fin A.branches) with h|h
  · exact no_branches A h
  let κ := Classical.choice h
  apply collision_128_of_block_growth hN hT hs A
  intro t b L D init hi hl hw ih
  have hb : 0 < b := by have := hw.length; omega
  refine long_step κ A.space L D init hi hl hw ih ?_ ?_ (D.diagA0_le hb) (D.diagA1_le hb)
  · exact fun P => P.scalarWitness κ hb 0.985 (by norm_num) (by norm_num)
  · intro r hr
    have h := (D.atCut r).2.diagLoad_budget κ hl.space (by simpa using A.space)
    exact h.trans_eq (by rw [D.atCut_length r, min_eq_left hr.le])

/-- Lower-bound form at any guaranteed average success probability. -/
theorem collision_rectangular_time_space_128 (hN : 2 ≤ N) (hNM : N ≤ M) (hT : 1 ≤ T)
    (hreg : M * N ≤ 2 ^ S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (p : ℝ) (hp : p ≤ collisionSuccess A) :
    (p / 128) * N ≤ (S : ℝ) * (T : ℝ) ^ (5/2 : ℝ) := by
  linarith only [collision_rectangular_128 hN hNM hT hreg A,
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) N)]

/-- Success at least two thirds costs N/192, independently of the domain size. -/
theorem collision_rectangular_two_thirds (hN : 2 ≤ N) (hNM : N ≤ M) (hT : 1 ≤ T)
    (hreg : M * N ≤ 2 ^ S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (hp : 2/3 ≤ collisionSuccess A) :
    (N : ℝ) / 192 ≤ (S : ℝ) * (T : ℝ) ^ (5/2 : ℝ) := by
  linarith only [collision_rectangular_time_space_128 hN hNM hT hreg A (2/3) hp]

/- The original declarations specialize the rectangular theorems to M = N. -/

theorem collision_128 (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S) :
    (N:ℝ) * collisionSuccess A ≤ 128 * (S:ℝ) * (T:ℝ) ^ (5/2:ℝ) :=
  collision_rectangular_128 hN le_rfl hT (by simpa only [sq] using hreg) A

theorem collision_time_space_128 (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (p : ℝ) (hp : p ≤ collisionSuccess A) :
    (p/128) * N ≤ (S:ℝ) * (T:ℝ) ^ (5/2:ℝ) :=
  collision_rectangular_time_space_128 hN le_rfl hT (by simpa only [sq] using hreg) A p hp

theorem collision_two_thirds (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hp : 2/3 ≤ collisionSuccess A) :
    (N:ℝ)/192 ≤ (S:ℝ) * (T:ℝ) ^ (5/2:ℝ) :=
  collision_rectangular_two_thirds hN le_rfl hT (by simpa only [sq] using hreg) A hp

end
end Collision
