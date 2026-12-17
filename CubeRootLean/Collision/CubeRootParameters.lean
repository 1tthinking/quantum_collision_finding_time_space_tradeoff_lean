module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parameters for the two information budgets

At the target scale `ε⁹ T = S + b`, the mask bias is `r = ε³`.
The endpoint entropy estimate divided by r then costs O(ε⁶ T log(2N)).
-/

@[expose] public section
namespace Collision.CubeRoot
open Real

theorem budget_parameters {N S T b : ℕ} {ε : ℝ}
    (ht : 1 ≤ T) (htn : T ≤ N) (hb : 1 ≤ b)
    (he : 0 < ε) (he' : ε < 1/2) (hscale : ε^9*T = (S : ℝ) + b) :
    0 < ε^3 ∧ ε^3 ≤ 1/4 ∧ 1/(N : ℝ) ≤ 4*ε^3 ∧
    2*((S : ℝ)*log 2 + b*log ((N : ℝ)^2+1) + 2) / ε^3 ≤
      16 * log (2 * N) * ε^6 * T := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast ht.trans htn
  have htn' : (T : ℝ) ≤ N := by exact_mod_cast htn
  have hs : (1 : ℝ) ≤ S + (b : ℝ) :=
    le_add_of_nonneg_of_le (Nat.cast_nonneg _) (by exact_mod_cast hb)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · exact (pow_le_pow_left₀ he.le he'.le 3).trans (by norm_num)
  · rw [div_le_iff₀ (by positivity : 0 < (N : ℝ))]
    have hpow : ε^9 ≤ ε^3 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
    exact (hs.trans_eq hscale.symm).trans
      (mul_le_mul (hpow.trans (by linarith [show 0 ≤ ε^3 by positivity]))
        htn' (Nat.cast_nonneg _) (by positivity))
  · have h2 : 1/2 ≤ log 2 := by
      have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
      rw [log_inv] at h
      linarith
    have hl : log 2 ≤ log (2 * (N : ℝ)) := log_le_log (by norm_num) (by linarith)
    have hsq : log ((N : ℝ)^2 + 1) ≤ 2 * log (2 * (N : ℝ)) := by
      have h := log_le_log (by positivity : 0 < (N : ℝ)^2 + 1)
        (show (N : ℝ)^2 + 1 ≤ (2 * (N : ℝ))^2 by nlinarith)
      rw [log_pow] at h
      exact_mod_cast h
    have hs' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) S)
    have hb' := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) b)
    have hmain := mul_le_mul hs (h2.trans hl) (by norm_num) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < ε^3)]
    calc
      _ ≤ 16 * log (2 * (N : ℝ)) * ((S : ℝ) + b) := by
        linarith only [hs', hb', hmain,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) S) ((by norm_num : (0 : ℝ) ≤ 1/2).trans
            (h2.trans hl))]
      _ = _ := by rw [← hscale]; ring

end Collision.CubeRoot
