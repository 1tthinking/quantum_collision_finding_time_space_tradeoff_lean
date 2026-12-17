module

public import Collision.CubeRootTradeoff
import Mathlib.Tactic

/-! # The optimal-time implication in Kewen/right.tex

This file takes the numerical inequality at the end of the proof in
the section labelled `sec:combine` as a hypothesis, including its additive 1. It proves a uniform
finite bound for all positive query counts. The hypothesis is used only
for T ≤ N, as in the paper. The constants are fixed before N, S and T.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real
noncomputable section

variable {N S T : ℕ} [NeZero N] {C : ℝ}

/-- Rewrite the paper's bound in integral powers. For T > N even the
probability cap is sufficient. -/
theorem ninth_power_of_paper (alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hT : 1 ≤ T) (hc : 1 ≤ C)
    (paper : T ≤ N → (N:ℝ) * collisionSuccess alg ≤ C * (1 + epsilon S T * (T:ℝ)^3)) :
    ((N:ℝ) * collisionSuccess alg)^9 ≤
      (2*C)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  obtain ⟨he,h₉,hle⟩ := epsilon_spec S T hT
  have hc' := zero_le_one.trans hc
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (N:ℝ) * collisionSuccess alg ≤ 2*C * (epsilon S T * (T:ℝ)^3) := by
    by_cases h : T ≤ N
    · apply (paper h).trans
      linarith only [mul_le_mul_of_nonneg_left (ht.trans hle) hc']
    · have hcap : collisionSuccess alg ≤ 1 :=
        success_le_one id alg.reportProb alg.reportProb_nonneg alg.sum_reportProb_le_one
      have hn : (N:ℝ) ≤ T := by exact_mod_cast (le_of_not_ge h)
      exact ((mul_le_of_le_one_right (Nat.cast_nonneg _) hcap).trans (hn.trans hle)).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
  calc
    _ ≤ (2*C * (epsilon S T * (T:ℝ)^3))^9 := (show Odd (9:ℕ) by decide).pow_le_pow.mpr hp
    _ = (2*C)^9 * (T:ℝ)^26 * (epsilon S T ^ 9 * T) := by ring
    _ = _ := by rw [h₉]

end
end Collision.CubeRoot

namespace Collision
open CubeRoot Real

/-- At constant success and at most A times the cube root of N queries, the
numerical tradeoff in `sec:combine` forces cube-root space up to logarithms.
There is no assumption of equal or comparable budgets. -/
theorem collision_optimal_space_of_paper_tradeoff {p A C : ℝ}
    (hp : 0 < p) (ha : 0 < A) (hc : 1 ≤ C) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T →
      (T:ℝ) ≤ A * (N:ℝ) ^ (1/3:ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg →
        (T ≤ N → (N:ℝ) * collisionSuccess alg ≤
          C * (1 + log (2 * (N:ℝ)))^d * (1 + epsilon S T * (T:ℝ)^3)) →
        c * (N:ℝ) ^ (1/3:ℝ) / (1 + log (2 * (N:ℝ)))^(9*d) ≤ S ∧
        (p/2) ^ (1/3:ℝ) * (N:ℝ) ^ (1/3:ℝ) ≤ T := by
  obtain ⟨K,hK,h⟩ := optimal_space_of_tradeoff hp ha (by linarith : 0 < 2*C) d
  refine ⟨K⁻¹, by positivity, ?_⟩
  intro n s t _ hn ht time alg prob paper
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 1 ≤ 1 + log (2 * (n:ℝ)) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have he := ninth_power_of_paper alg ht
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (n := d) hl)) paper
  rw [← mul_assoc 2 C] at he
  have hs := h n s t hn ht time alg prob he
  refine ⟨?_, collision_query_cube_root ht alg hp prob⟩
  have hl' := zero_lt_one.trans_le hl
  rw [div_le_iff₀ (by positivity), inv_mul_le_iff₀ hK]
  exact hs.trans_eq (by ring)

end Collision
