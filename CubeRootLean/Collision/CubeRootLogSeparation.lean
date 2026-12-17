module

public import Collision.CubeRootTradeoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # A numerical separation for the logarithmic tradeoff

For arbitrarily large integer problem sizes one can set `T = N^(1/3)`
and make `S/T` arbitrarily small while satisfying the numerical success
bound with a single logarithm, leading constant one, and success one.
The same numbers satisfy the power bound with exponent `5/2` on time.
This is a statement about inequalities in the budgets alone. It makes
no claim that circuits attaining these parameters exist.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real
noncomputable section

/-- If time is `k` times space, then the ninth-root parameter is at least
`1/k`. The block-size term can only increase it. -/
private theorem one_le_mul_epsilon {k S T : ℕ} (hk : 1 ≤ k)
    (hs : 1 ≤ S) (ht : T = k * S) : 1 ≤ (k:ℝ) * epsilon S T := by
  have hT : 1 ≤ T := by rw [ht]; exact Nat.mul_pos hk hs
  obtain ⟨he, heq, _⟩ := epsilon_spec S T hT
  rcases le_total (epsilon S T) 1 with h | h
  · have hs' : (0:ℝ) < S := by positivity
    apply (mul_le_mul_iff_left₀ hs').mp
    calc
      1 * (S:ℝ) ≤ (S:ℝ) + ⌈√(T:ℝ)⌉₊ := by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)
      _ = (epsilon S T)^9 * T := heq.symm
      _ ≤ epsilon S T * T := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one he.le h (by decide)) (Nat.cast_nonneg _)
      _ = (k:ℝ) * epsilon S T * S := by rw [ht, Nat.cast_mul]; ring
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) h

/-- Even combined with the power bound, one logarithmic factor allows
arbitrarily small space relative to the exact cube-root time budget. -/
theorem log_separation {c : ℝ} (hc : 0 < c) (n₀ : ℕ) :
    ∃ N T S : ℕ, max n₀ 2 ≤ N ∧ 1 ≤ T ∧ 1 ≤ S ∧
      (T:ℝ) = (N:ℝ) ^ (1/3:ℝ) ∧ (S:ℝ) < c * T ∧
      (N:ℝ) ≤ (1 + log (2 * (N:ℝ))) * (1 + epsilon S T * (T:ℝ)^3) ∧
      (N:ℝ) ≤ 128 * (S:ℝ) * (T:ℝ) ^ (5/2:ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1/c) ((max n₀ 2 : ℕ) : ℝ))
  obtain ⟨hck, hk₀⟩ := max_lt_iff.mp hk
  have hk' : max n₀ 2 ≤ k := by exact_mod_cast hk₀.le
  have hk₁ : 1 ≤ k := by omega
  let S := 2^k
  let T := k*S
  let N := T^3
  have hks : k ≤ S := k.lt_two_pow_self.le
  have hs : 1 ≤ S := hk₁.trans hks
  have hst : S ≤ T := Nat.le_mul_of_pos_left S hk₁
  have ht : 1 ≤ T := hs.trans hst
  have htn : T ≤ N := le_self_pow₀ ht (by decide)
  have ht' : (0:ℝ) < T := by positivity
  have hn : (N:ℝ) = (T:ℝ)^3 := Nat.cast_pow _ _
  have hT : (T:ℝ) = k * (S:ℝ) := Nat.cast_mul _ _
  refine ⟨N,T,S,hk'.trans (hks.trans (hst.trans htn)),ht,hs,?_,?_,?_,?_⟩
  · rw [hn, ← Real.rpow_natCast_mul ht'.le]
    norm_num
  · have h : 1 < c * (k:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hck
    rw [hT, ← mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) h
  · have hlog : (k:ℝ) ≤ 1 + log (2 * (N:ℝ)) := by
      have hsn : (S:ℝ)^3 ≤ (N:ℝ) := by rw [hn]; gcongr
      have hsmall : (S:ℝ)^3 ≤ 2 * (N:ℝ) := by linarith
      have hl := Real.log_le_log (by positivity) hsmall
      have hS : (S:ℝ) = 2^k := by simp [S]
      rw [hS, Real.log_pow, Real.log_pow] at hl
      have h2 : 1 ≤ 3 * log 2 := by linarith [Real.log_two_gt_d9]
      push_cast at hl
      linarith only [hl, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
    have he := one_le_mul_epsilon hk₁ hs (show T = k*S from rfl)
    calc
      (N:ℝ) = 1 * (T:ℝ)^3 := by rw [hn, one_mul]
      _ ≤ ((k:ℝ) * epsilon S T) * (T:ℝ)^3 := by gcongr
      _ = (k:ℝ) * (epsilon S T * (T:ℝ)^3) := mul_assoc _ _ _
      _ ≤ (1 + log (2 * (N:ℝ))) * (1 + epsilon S T * (T:ℝ)^3) := by
        have hp := (epsilon_spec S T ht).1
        exact mul_le_mul hlog (le_add_of_nonneg_left zero_le_one) (by positivity)
          ((Nat.cast_nonneg k).trans hlog)
  · have hroot : √(T:ℝ) ≤ (S:ℝ) := by
      rw [Real.sqrt_le_iff, hT, sq]
      exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hks) (by positivity)⟩
    calc
      (N:ℝ) = √(T:ℝ) * (T:ℝ) ^ (5/2:ℝ) := by
        rw [hn, Real.sqrt_eq_rpow, ← Real.rpow_add ht',
          show (1/2:ℝ) + 5/2 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ 128 * (S:ℝ) * (T:ℝ) ^ (5/2:ℝ) :=
        mul_le_mul_of_nonneg_right
          (hroot.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity)

end
end Collision.CubeRoot
