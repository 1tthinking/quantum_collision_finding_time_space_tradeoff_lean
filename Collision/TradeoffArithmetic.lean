module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! Arithmetic for the 128 time-space bound. Spaces and query counts are natural
numbers. The large-query recurrence uses integer blocks chosen from the endpoint. -/

@[expose] public section
namespace Collision.Tradeoff
open Real
noncomputable section

def budget (S T : ℕ) : ℝ := √(128 * (S : ℝ)) * (T : ℝ) ^ (5 / 4 : ℝ)

theorem budget_sq (S T : ℕ) :
    budget S T ^ 2 = 128 * (S : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) := by
  unfold budget
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem five_halves (t : ℝ) (ht : 0 ≤ t) :
    t ^ (5 / 2 : ℝ) = (√t)^5 := by
  rw [← Real.rpow_natCast (√t) 5, ← Real.rpow_div_two_eq_sqrt _ ht]
  norm_num

theorem cubic_to_budget (S T : ℕ) (ht : T ≤ (72*S)^2) :
    (4/3 : ℝ) * T * √(T : ℝ) ≤ budget S T := by
  have hs : √(T : ℝ) ≤ 72 * S := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast ht⟩
  apply le_of_sq_le_sq _ (by unfold budget; positivity)
  rw [budget_sq, five_halves _ (by positivity)]
  calc
    _ = 16/9 * √(T : ℝ) * √(T : ℝ)^5 := by
      have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)
      linear_combination -(16/9 : ℝ) * (√(T : ℝ))^2 * (√(T : ℝ)^2 + T) * h
    _ ≤ 16/9 * (72 * S) * √(T : ℝ)^5 := by gcongr
    _ = _ := by ring

theorem one_to_budget {S : ℕ} (hS : 1 ≤ S) : √2 ≤ budget S 1 := by
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  simp only [budget, Nat.cast_one, one_rpow, mul_one]
  exact Real.sqrt_le_sqrt (by linarith)

/-- A counterexample cannot have small workspace. We charge both registers. -/
private theorem size_lower {S : ℕ} (h : 1 ≤ S)
    (hx : (128*S*(72*S)^5)^2 < 2^S) : 164 ≤ S := by
  have jump (lo hi : ℕ) (hl : lo ≤ S) (hh : 2^hi ≤ (128*lo*(72*lo)^5)^2) : hi < S := by
    by_contra! hle
    have h1 : 2^S ≤ 2^hi := by gcongr
    have h2 : (128*lo*(72*lo)^5)^2 ≤ (128*S*(72*S)^5)^2 := by gcongr
    exact (not_lt.mpr (h1.trans (hh.trans h2))) hx
  have h₁ := jump 1 75 h (by norm_num)
  have h₂ := jump 75 149 h₁.le (by norm_num)
  have h₃ := jump 149 162 h₂.le (by norm_num)
  have h₄ := jump 162 163 h₃.le (by norm_num)
  omega

theorem large_space {N S T : ℕ} (hs : 1 ≤ S) (hreg : N^2 ≤ 2^S)
    (ht : (72*S)^2 < T)
    (h : 128 * (S : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) < N) : 164 ≤ S := by
  rw [five_halves _ (by positivity)] at h
  have hroot : (72 : ℝ)*S ≤ √(T : ℝ) :=
    ((Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast ht)).le
  have hN : 128*S*(72*S)^5 < N := by
    have he : 128*(S : ℝ)*(72*S)^5 < N := lt_of_le_of_lt (by gcongr) h
    exact_mod_cast he
  exact size_lower hs (lt_of_lt_of_le (by gcongr) hreg)

/-- No padding or rounding hypothesis on the algorithm is required. -/
theorem select_block {n : ℕ} (hn : 10000^2 ≤ n) :
    ∃ t b : ℕ, n = t + b ∧ 0 < t ∧ 2400 ≤ b ∧
      (2419/10000 : ℝ)*√(t : ℝ) ≤ b ∧ (b : ℝ) ≤ 2421/10000 * √(t : ℝ) := by
  let x := √(n : ℝ)
  have hx : 10000 ≤ x := by
    have h : (10000 : ℝ)^2 ≤ n := by exact_mod_cast hn
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)).symm.le.trans (Real.sqrt_le_sqrt h)
  let b := ⌊(242/1000 : ℝ)*x⌋₊
  have hb : (b : ℝ) ≤ 242/1000*x := Nat.floor_le (by dsimp [x]; positivity)
  have hb' : 242/1000*x < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : x^2 = n := Real.sq_sqrt (by positivity)
  have hbmin : 2400 ≤ b := by exact_mod_cast (show (2400:ℝ) ≤ b by linarith)
  have hbn : b < n := by
    have : (b : ℝ) < n := by nlinarith
    exact_mod_cast this
  let t := n-b
  have he : n=t+b := (Nat.sub_add_cancel hbn.le).symm
  have ht : (n : ℝ) = t + (b : ℝ) := by exact_mod_cast he
  have hlo : √(t : ℝ) ≤ x := Real.sqrt_le_sqrt (by linarith)
  have hhi : x - 1 ≤ √(t : ℝ) := by
    have h : (x-1)^2 ≤ (t : ℝ) := by nlinarith
    exact (Real.sqrt_sq (by linarith : 0 ≤ x-1)).symm.le.trans (Real.sqrt_le_sqrt h)
  exact ⟨t, b, he, Nat.sub_pos_of_lt hbn, hbmin, by linarith, by linarith⟩

/-- Supporting line to the five-fourths power at the left endpoint. -/
theorem budget_step (S t b : ℕ) (ht : 0 < t) :
    budget S t + √200 * b * √(S : ℝ) * √(√(t : ℝ)) ≤ budget S (t+b) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h := one_add_mul_self_le_rpow_one_add
    (show (-1 : ℝ) ≤ (b : ℝ)/t by linarith [show (0:ℝ) ≤ (b : ℝ)/t by positivity])
    (show (1:ℝ) ≤ 5/4 by norm_num)
  have e : √(√(t:ℝ)) = (t:ℝ) ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht'.le]; norm_num
  have e' : √200 = (5/4 : ℝ)*√128 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5/4), ← Real.sqrt_mul (by positivity)]
    norm_num
  unfold budget
  rw [Nat.cast_add, Real.sqrt_mul (by norm_num), e, e']
  calc
    _ = √128 * √(S:ℝ) * ((t : ℝ) ^ (5/4 : ℝ) * (1+5/4*((b:ℝ)/t))) := by
      have hpow : (t:ℝ) ^ (5/4:ℝ) = (t:ℝ) ^ (1/4:ℝ) * t := by
        rw [show (5/4:ℝ) = 1/4 + 1 by norm_num, Real.rpow_add ht', Real.rpow_one]
      rw [hpow]
      field_simp
    _ ≤ √128 * √(S:ℝ) * ((t : ℝ) ^ (5/4 : ℝ) * (1+(b:ℝ)/t) ^ (5/4 : ℝ)) := by gcongr
    _ = _ := by
      rw [← Real.mul_rpow ht'.le (by positivity)]
      congr 2
      field_simp

end
end Collision.Tradeoff
