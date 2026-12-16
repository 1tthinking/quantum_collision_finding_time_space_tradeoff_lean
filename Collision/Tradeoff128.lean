module

public import Collision.Theorem11
public import Collision.DiagonalReadout
public import Collision.TradeoffBudget
public import Collision.DiagonalBlockCore

/-! # Explicit coefficient 128 for the collision time-space tradeoff

The query-only region and probability cap are unconditional. The reduction
for large query counts uses a one-block estimate on actual circuit segments. -/

@[expose] public section
namespace Collision
open Real Finset
open scoped BigOperators
noncomputable section

namespace Tradeoff
variable {M N T S d m : ℕ}

theorem space_pos (hN : 2 ≤ N) (hreg : N^2 ≤ 2^S) : 1 ≤ S := by
  by_contra! h
  have he : S = 0 := by omega
  have h2 : (2:ℕ)^2 ≤ N^2 := by gcongr
  rw [he, pow_zero] at hreg
  omega

theorem short_prefix (hS : 1 ≤ S) (hT : 1 ≤ T) (ht : T ≤ (72*S)^2)
    (P : Circuit (Fin M) (Fin N) (Fin d) (Fin m) T)
    (init : Fin m → Fin d → ℂ) (hi : ∑ i, mass (init i) ≤ 1) [NeZero N] :
    √2 + P.diagonal init ≤ budget S T := by
  by_cases h : T = 1
  · subst T
    rw [P.diagonal_one init hi, add_zero]
    exact one_to_budget hS
  exact (P.diagonal_cubic init hi (by omega)).trans (cubic_to_budget S T ht)

theorem from_diagonal [NeZero N]
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (h : √2 + A.circuit.diagonal A.init ≤ budget S T) :
    (N:ℝ)*collisionSuccess A ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ) := by
  have he : √((N:ℝ)*collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  rw [← budget_sq]
  exact (Real.sqrt_le_iff.mp (he.trans h)).2

theorem cap [NeZero N] (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (h : (N:ℝ) ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ)) :
    (N:ℝ)*collisionSuccess A ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ) := by
  have hp : collisionSuccess A ≤ 1 :=
    success_le_one id A.reportProb A.reportProb_nonneg A.sum_reportProb_le_one
  exact (mul_le_of_le_one_right (by positivity) hp).trans h

/-- The three constraints on a nontrivial long prefix, including the charge
for the two query registers. Here N is the range size. -/
structure Large (N S n : ℕ) : Prop where
  registers : N^2 ≤ 2^S
  queries : (72*S)^2 < n
  uncapped : 128 * (S : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) < N
  space : 164 ≤ S

/-- Only a narrow interval of integer block sizes is needed. -/
structure Window (t b : ℕ) : Prop where
  positive : 0 < t
  length : 2400 ≤ b
  lower : (2419/10000 : ℝ)*√(t : ℝ) ≤ b
  upper : (b : ℝ) ≤ 2421/10000 * √(t : ℝ)

/-- The last argument is the domain size. It defaults to the range size. -/
def BlockGrowth (N S d m : ℕ) (M : ℕ := N) : Prop :=
  ∀ {t b : ℕ} (L : Circuit (Fin M) (Fin N) (Fin d) (Fin m) t)
    (D : Circuit (Fin M) (Fin N) (Fin d) (Fin m) b)
    (init : Fin m → Fin d → ℂ), (∑ i, mass (init i)) ≤ 1 →
    Large N S (t+b) → Window t b →
    √2 + L.diagonal init ≤ budget S t →
    √2 + (L.append D).diagonal init ≤ budget S (t+b)

theorem induction_on_blocks [NeZero N] (hS : 1 ≤ S) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (hcap : 128 * (S : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) < N)
    (step : BlockGrowth N S d m M)
    (P : Circuit (Fin M) (Fin N) (Fin d) (Fin m) T)
    (init : Fin m → Fin d → ℂ) (hi : ∑ i, mass (init i) ≤ 1) :
    √2 + P.diagonal init ≤ budget S T := by
  induction T using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ (72*S)^2
    · exact short_prefix hS hT hn P init hi
    have hs := large_space hS hreg (not_le.mp hn) hcap
    have hl : 10000^2 ≤ n := by
      have h0 : (10000:ℕ)^2 ≤ (72*S)^2 := by gcongr; omega
      exact h0.trans (not_le.mp hn).le
    obtain ⟨t,b,he,ht,hb,hlo,hhi⟩ := select_block hl
    obtain ⟨b',L,D,heq⟩ := P.split_exists t (by omega)
    cases heq
    have heb : b = b' := by omega
    subst b'
    have hc : 128 * (S : ℝ) * (t : ℝ) ^ (5 / 2 : ℝ) < N :=
      lt_of_le_of_lt (by gcongr; omega) hcap
    exact step L D init hi ⟨hreg,not_le.mp hn,hcap,hs⟩ ⟨ht,hb,hlo,hhi⟩
      (ih t (by omega) ht hc L)

end Tradeoff

open Tradeoff
variable {M N T S : ℕ}

/-- Unconditional short-run and saturation regimes of the 128 bound. -/
theorem collision_128_small (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (h : T ≤ (72*S)^2 ∨ S ≤ 163 ∨ (N:ℝ) ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ)) :
    (N:ℝ)*collisionSuccess A ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ) := by
  let _ : NeZero N := ⟨by omega⟩
  have hs := space_pos hN hreg
  by_cases hc : (N:ℝ) ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ)
  · exact cap A hc
  by_cases ht : T ≤ (72*S)^2
  · exact from_diagonal A (short_prefix hs hT ht A.circuit A.init A.init_mass)
  have hw := large_space hs hreg (not_le.mp ht) (not_le.mp hc)
  have hsmall := (h.resolve_left ht).resolve_right hc
  omega

/-- Reduction for arbitrary query counts. The block estimate controls the
growth of the centered amplitude on long prefixes. -/
theorem collision_128_of_block_growth (hN : 2 ≤ N) (hT : 1 ≤ T) (hreg : N^2 ≤ 2^S)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (step : BlockGrowth N S A.dim A.branches M) :
    (N:ℝ)*collisionSuccess A ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ) := by
  let _ : NeZero N := ⟨by omega⟩
  by_cases hc : (N:ℝ) ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ)
  · exact cap A hc
  exact from_diagonal A (induction_on_blocks (space_pos hN hreg) hT hreg
    (not_le.mp hc) step A.circuit A.init A.init_mass)

end
end Collision
