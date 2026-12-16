module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The probability bound in equation (1.1) and its time–space consequence. -/

@[expose] public section
namespace Collision

/-- `T` counts oracle queries, `S` counts accessible bits and qubits (including
query registers), and `M` is the number of possible oracle outputs. `C` is a
single absolute constant shared by all instances of both search problems. -/
noncomputable def successBound (C : ℝ) (M T S : ℕ) : ℝ :=
  let τ : ℝ := T + 1
  let queryOnly := τ ^ 3
  let timeSpace := τ ^ (8 / 3 : ℝ) * (S + 1 : ℝ) ^ (2 / 3 : ℝ)
  min 1 (C / M * min queryOnly timeSpace)

/-- The time–space tradeoff without fractional exponents. If an algorithm has
success `p`, then equation (1.1) implies `(M p)³ ≤ C³ (T+1)⁸ (S+1)²`.
At constant success this gives `(T+1)⁴(S+1) = Ω(M^(3/2))`. -/
theorem time_space_tradeoff {C p : ℝ} {M T S : ℕ} (hM : 0 < M) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (h : p ≤ successBound C M T S) :
    (M * p)^3 ≤ C^3 * ((T : ℝ)+1)^8 * ((S : ℝ)+1)^2 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : 0 ≤ (T : ℝ)+1 := by positivity
  have hs : 0 ≤ (S : ℝ)+1 := by positivity
  have hx := (h.trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (div_nonneg hC hm.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hx
  have hcub := pow_le_pow_left₀ (mul_nonneg hp hm.le) hx 3
  simp only [mul_pow] at hcub
  rw [← Real.rpow_mul_natCast ht, ← Real.rpow_mul_natCast hs] at hcub
  norm_num at hcub
  simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using hcub

end Collision
