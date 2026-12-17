module

public import Collision.CubeRootXorBound
import Mathlib.Tactic

/-! # Resource overhead of an XOR simulation

Tripling the time and multiplying the space allowance by four only
changes a numerical constant. When 3T exceeds the table size, the
probability cap suffices.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real
noncomputable section

def tradeConstant : ℝ := 108 * (2048 * (64 * (10:ℝ)^9)^3)

theorem tradeConstant_pos : 0 < tradeConstant := by unfold tradeConstant; positivity

variable {N T S : ℕ}

private theorem triple_block (T : ℕ) :
    (⌈√(3 * (T:ℝ))⌉₊:ℝ) ≤ 4 * (⌈√(T:ℝ)⌉₊:ℝ) := by
  suffices h : ⌈√(3 * (T:ℝ))⌉₊ ≤ 4 * ⌈√(T:ℝ)⌉₊ by exact_mod_cast h
  apply Nat.ceil_le.mpr
  push_cast
  have hb := (Real.sqrt_le_iff.mp (Nat.le_ceil (√(T:ℝ)))).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) T]⟩

theorem simulation_cost (hn : 2 ≤ N) :
    (2048 * intervalFactor N ^ 3)^9 * ((↑(3*T) : ℝ))^26 *
        ((↑(4*S) : ℝ) + ⌈√((↑(3*T) : ℝ))⌉₊) ≤
      (tradeConstant * logBudget N ^ 15)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  have hl := zero_lt_one.trans_le (logBudget_one (by omega : 1 ≤ N))
  let x := 2048 * intervalFactor N ^ 3
  have hx : 0 < x := by unfold x intervalFactor; positivity
  have hc : tradeConstant * logBudget N ^ 15 = 108*x := by
    unfold tradeConstant x intervalFactor
    ring
  rw [hc]
  push_cast
  have hb : 4*(S:ℝ) + ↑⌈√(3 * (T:ℝ))⌉₊ ≤ 4 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
    rw [mul_add]
    exact add_le_add_right (triple_block _) _
  apply (mul_le_mul_of_nonneg_left hb (by unfold intervalFactor; positivity)).trans
  change x^9 * (3*(T:ℝ))^26 * _ ≤ _
  have hnum : (3:ℝ)^26 * 4 ≤ 108^9 := by norm_num
  calc
    _ = (3^26 * 4) * (x^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊)) := by ring
    _ ≤ 108^9 * (x^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊)) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

theorem dense_time (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hn : 2 ≤ N) (ht : 1 ≤ T) (htn : N ≤ 3*T) :
    ((N:ℝ) * collisionSuccess A)^9 ≤
      (tradeConstant * logBudget N ^ 15)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  let : NeZero N := ⟨by omega⟩
  have hp : collisionSuccess A ≤ 1 :=
    success_le_one id A.reportProb A.reportProb_nonneg A.sum_reportProb_le_one
  have hl := logBudget_one (by omega : 1 ≤ N)
  have hc : 3 ≤ tradeConstant * logBudget N ^ 15 :=
    (show (3:ℝ) ≤ tradeConstant by unfold tradeConstant; norm_num).trans
      (le_mul_of_one_le_right tradeConstant_pos.le (one_le_pow₀ hl))
  have hb : 1 ≤ ⌈√(T:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hb' : 1 ≤ (S:ℝ) + ⌈√(T:ℝ)⌉₊ :=
    le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hb)
  have hn' : (N:ℝ) ≤ 3*T := by exact_mod_cast htn
  apply ((show Odd (9:ℕ) by decide).pow_le_pow.mpr
    ((mul_le_of_le_one_right (Nat.cast_nonneg N) hp).trans hn')).trans
  rw [mul_pow]
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  exact (mul_le_mul (pow_le_pow_left₀ (by norm_num) hc 9)
    (pow_le_pow_right₀ hT (by decide : 9 ≤ 26)) (by positivity)
    (pow_nonneg (le_trans (by norm_num) hc) _)).trans
    (le_mul_of_one_le_right (by have := tradeConstant_pos; positivity) hb')

end
end Collision.CubeRoot
