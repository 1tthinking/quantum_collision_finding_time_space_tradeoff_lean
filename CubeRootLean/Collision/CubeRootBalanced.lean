module

public import Collision.CubeRootFamily

/-! # Equal or comparable query and space budgets

The finite theorem applies to an arbitrary domain and a common resource
budget. The family theorem only requires a one-sided comparison.
Neither result needs the numerical tradeoff from the paper.
-/

@[expose] public section
namespace Collision

/-- An algorithm with a common budget B for query slots and workspace
requires B ≥ (p N / 2)^(1/3) when it succeeds with probability at least p. -/
theorem collision_equal_budget {M N B : ℕ} [NeZero N] (hB : 1 ≤ B)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) B B)
    {p : ℝ} (hp : 0 < p) (hsuccess : p ≤ collisionSuccess A) :
    (p / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (B : ℝ) :=
  collision_query_cube_root hB A hp hsuccess

namespace CubeRoot
open Asymptotics Filter

/-- Constant success gives both lower bounds if the query count is at
most a constant times the space budget. This includes S = T. -/
theorem balanced_omega {T S : ℕ → ℕ}
    (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
    {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))
    (balance : (fun n => (T n:ℝ)) =O[atTop] (fun n => (S n:ℝ))) :
    ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (S n:ℝ))) ∧
    ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  have ht := query_omega alg hp success
  exact ⟨ht.trans balance, ht⟩

end CubeRoot
end Collision
