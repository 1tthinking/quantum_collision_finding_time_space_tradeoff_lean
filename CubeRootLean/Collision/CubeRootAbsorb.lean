module

public import Collision.Theorem11
import Mathlib.Tactic

/-! # Bounding a block of queries by the space budget

At constant success with `T ≤ A N^(1/3)`, the time-space branch of Theorem 1.1
already forces `√T = O(S)`. This allows a block of length `⌈√T⌉` to be charged
to space in a stronger tradeoff.
-/

@[expose] public section
namespace Collision.CubeRoot

/-- Combining the two cubic estimates leaves one power of the query count. -/
private theorem cancel_queries {t s q D K : ℝ} (ht : 0 < t) (hD : 0 < D)
    (hquery : t ^ 3 ≤ D * q) (htrade : q ^ 3 ≤ K ^ 3 * t ^ 8 * s ^ 2) :
    t ≤ D ^ 3 * K ^ 3 * s ^ 2 := by
  apply (mul_le_mul_iff_right₀ (show 0 < t ^ 8 by positivity)).mp
  calc
    _ = (t ^ 3) ^ 3 := by ring
    _ ≤ (D * q) ^ 3 := pow_le_pow_left₀ (by positivity) hquery _
    _ = D ^ 3 * q ^ 3 := mul_pow _ _ _
    _ ≤ D ^ 3 * (K ^ 3 * t ^ 8 * s ^ 2) := by gcongr
    _ = _ := by ring

/-- The comparison constant depends only on the guaranteed success probability
and the constant in the upper bound on the number of queries. -/
theorem block_le_space {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T →
      (T : ℝ) ≤ A * (N : ℝ) ^ (1 / 3 : ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg → (S : ℝ) + ⌈√(T : ℝ)⌉₊ ≤ C * S := by
  obtain ⟨K, hK, collision, _⟩ := theorem_1_1
  let D := (2 * A) ^ 3 / p
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 + 2 * √(D ^ 3 * K ^ 3), by positivity, ?_⟩
  intro N S T _ hN hT htime alg hsuccess
  have hs : 1 ≤ (S : ℝ) := by
    have hcard : N ≤ 2 ^ S := by simpa using alg.card_le_two_pow hT
    have : 1 ≤ S := by
      by_contra! h
      rw [show S = 0 by omega, pow_zero] at hcard
      omega
    exact_mod_cast this
  have htrade := time_space_tradeoff (NeZero.pos N) hp.le hK.le
    (hsuccess.trans (collision N N T S alg))
  have hquery : ((T : ℝ) + 1) ^ 3 ≤ D * ((N : ℝ) * p) := by
    have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
    calc
      _ ≤ (2 * A * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [ht, htime]
      _ = (2 * A) ^ 3 * N := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
        norm_num
      _ = _ := by unfold D; field_simp
  have hbound := cancel_queries (by positivity) hD hquery htrade
  have hroot : √(T : ℝ) ≤ √(D ^ 3 * K ^ 3) * ((S : ℝ) + 1) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, (le_add_of_nonneg_right zero_le_one).trans hbound⟩
  have hs' := mul_le_mul_of_nonneg_left (show (S : ℝ) + 1 ≤ 2 * S by linarith)
    (Real.sqrt_nonneg (D ^ 3 * K ^ 3))
  linarith only [hs, hroot.trans hs', Nat.ceil_lt_add_one (Real.sqrt_nonneg (T : ℝ))]

end Collision.CubeRoot
