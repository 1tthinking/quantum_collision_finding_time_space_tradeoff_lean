module

public import Collision.CubeRootSimulationCost
public import Collision.CubeRootSimulation
import Mathlib.Tactic

/-! # Optimal-time collision finding for arbitrary algorithms

The hypotheses on the asymptotic theorem are a fixed positive average
success probability and a polylogarithmic time overhead. The workspace
is independent of the query count. The proof includes permutation queries
and unreported measurement outcomes.
-/

@[expose] public section
namespace Collision
open CubeRoot Real Filter Asymptotics
noncomputable section

section
variable {N S T : ℕ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)

/-- Finite time-space tradeoff in the full query model. -/
theorem collision_tradeoff (hn : 2 ≤ N) (ht : 1 ≤ T) :
    ((N:ℝ) * collisionSuccess A)^9 ≤
      (tradeConstant * logBudget N ^ 15)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  by_cases htn : 3*T ≤ N
  · by_cases hs : 0 < collisionSuccess A
    · obtain ⟨A',hx,hp⟩ := xor_simulation A hn ht hs
      rw [← hp]
      exact (xor_tradeoff A' hn (by omega) htn (hp.symm ▸ hs) hx).trans (simulation_cost hn)
    · have hl := zero_lt_one.trans_le (logBudget_one (by omega : 1 ≤ N))
      have h₀ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N) (le_of_not_gt hs)
      have hc := tradeConstant_pos
      apply ((show Odd (9:ℕ) by decide).pow_le_pow.mpr h₀).trans
      rw [zero_pow (by decide : 9 ≠ 0)]
      positivity
  · exact dense_time A hn ht (by omega)

/-- The success estimate with an explicit logarithmic loss. -/
theorem collision_success_estimate (hn : 2 ≤ N) (ht : 1 ≤ T) :
    (N:ℝ) * collisionSuccess A ≤
      tradeConstant * logBudget N ^ 15 * (epsilon S T * (T:ℝ)^3) := by
  have he := (epsilon_spec S T ht).2.1
  apply (show Odd (9:ℕ) by decide).pow_le_pow.mp
  apply (collision_tradeoff A hn ht).trans_eq
  rw [← he]
  ring

end

/-- Uniform finite statement at optimal time, with the constant chosen
before the oracle size, algorithm and resource budgets. -/
theorem collision_optimal_space {p A : ℝ} (hp : 0 < p) (ha : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ N S T : ℕ, 2 ≤ N → 1 ≤ T →
      (T:ℝ) ≤ A * (N:ℝ) ^ (1/3:ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg →
        c * (N:ℝ) ^ (1/3:ℝ) / (1 + log (2 * (N:ℝ)))^135 ≤ S ∧
        (p/2) ^ (1/3:ℝ) * (N:ℝ) ^ (1/3:ℝ) ≤ T := by
  obtain ⟨K,hK,h⟩ := optimal_space_of_tradeoff hp ha tradeConstant_pos 15
  refine ⟨K⁻¹, by positivity, ?_⟩
  intro n s t hn ht time alg prob
  let : NeZero n := ⟨by omega⟩
  have hs := h n s t hn ht time alg prob (collision_tradeoff alg hn ht)
  refine ⟨?_, collision_query_cube_root ht alg hp prob⟩
  have hl : 0 < 1 + log (2 * (n:ℝ)) :=
    zero_lt_one.trans_le (logBudget_one (by omega : 1 ≤ n))
  rw [div_le_iff₀ (by positivity), inv_mul_le_iff₀ hK]
  exact hs.trans_eq (by ring)

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

include hp success

/-- For each fixed overhead exponent a, the proof gives space at least
a constant times the cube root divided by logBudget^(26a+135). -/
theorem collision_space_tilde {a : ℕ}
    (time : (fun n => (T n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 135)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_tradeoff alg hp success time tradeConstant_pos 15
  filter_upwards [eventually_ge_atTop 2, eventually_queries alg hp success] with n hn ht
  exact collision_tradeoff (alg n) hn ht

/-- With constant success and time at most a cube root up to logarithms,
space is at least a cube root up to logarithms. The query lower bound
itself has no logarithmic loss. -/
theorem collision_tilde (time : TildeTime T) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  exact ⟨⟨26*a + 135, collision_space_tilde alg hp success ha⟩, query_omega alg hp success⟩

/-- The exponent formulation permits any subpolynomial overhead in time. -/
theorem collision_space_exponent
    (time : ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, (T n:ℝ) ≤ (n:ℝ) ^ (1/3 + a : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (1/3 - δ : ℝ) ≤ (S n:ℝ) := by
  intro δ hδ
  filter_upwards [success, eventually_queries alg hp success, eventually_ge_atTop 2,
    time (δ/100) (by positivity), eventually_space_of_tradeoff hp tradeConstant_pos 15 hδ]
    with n hs ht hn htime h
  exact h (S n) (T n) ht htime (alg n) hs (collision_tradeoff (alg n) hn ht)

end
end Collision
