module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! # Entropy of a rarely observed index

The pooled outcome is `none`. The probability of a non-pooled outcome
is bounded in the mean over the masks, as in (small-index) of Kewen/right.tex.
All entropies use natural logarithms.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real
open scoped BigOperators

variable {Ω J : Type} [Fintype Ω] [Fintype J]

/-- Tangent to `-x log x` at `1/a`, including the case `x = 0`. -/
private theorem entropy_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    negMulLog x ≤ a⁻¹ + (log a - 1) * x := by
  have h := negMulLog_le_one_sub_self (mul_nonneg hx ha.le)
  rw [negMulLog_mul, show negMulLog a = -a * log a from rfl] at h
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add, mul_inv_cancel₀ ha.ne']
  linarith only [h]

private theorem entropy_pooled (p : Option J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) {a : ℝ} (ha : 0 < a) :
    (∑ j, negMulLog (p j)) ≤ (Fintype.card J : ℝ) * a⁻¹ + log a * ∑ j, p (some j) := by
  have h := sum_le_sum (s := univ) fun (j : J) _ => entropy_tangent ha (hp (some j))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  rw [Fintype.sum_option] at hp1 ⊢
  linarith only [h, hp1, negMulLog_le_one_sub_self (hp none)]

variable (w : Ω → ℝ) (p : Ω → Option J → ℝ) {r : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (hp : ∀ ω j, 0 ≤ p ω j) (hp1 : ∀ ω, ∑ j, p ω j = 1)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : (∑ ω, w ω * ∑ j, p ω (some j)) ≤ r)

include hw hw1 hp hp1 hr hr1 hm

/-- Mean entropy when all non-pooled outcomes together have mean mass
at most `r`. The index type `J` may be empty. -/
theorem small_index :
    (∑ ω, w ω * ∑ j, negMulLog (p ω j)) ≤
      r * (1 + log (((Fintype.card J : ℝ) + 1) / r)) := by
  let a := ((Fintype.card J : ℝ) + 1) / r
  have ha : 0 < a := by unfold a; positivity
  have ha1 : 1 ≤ a := (one_le_div hr).mpr
    (hr1.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hc : (Fintype.card J : ℝ) * a⁻¹ ≤ r := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    dsimp [a]
    rw [mul_div_cancel₀ _ hr.ne']
    exact le_add_of_nonneg_right zero_le_one
  have h := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (entropy_pooled (p ω) (hp ω) (hp1 ω) ha) (hw ω)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul,
    mul_left_comm (w _) (log a), ← mul_sum] at h
  change _ ≤ r * (1 + log a)
  linarith only [h, hc, mul_le_mul_of_nonneg_left hm (log_nonneg ha1)]

/-- For a polynomial number of sectors and `r ≥ 1/N`, the logarithmic
loss is at most six times `log (2*N)`. -/
theorem small_index_log {N : ℕ} (hN : 1 ≤ N) (hrN : 1 / (N : ℝ) ≤ r)
    (hJ : Fintype.card J ≤ 4*N^3) :
    (∑ ω, w ω * ∑ j, negMulLog (p ω j)) ≤ 6*r*log (2*N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hj : (Fintype.card J : ℝ) ≤ 4*(N:ℝ)^3 := by exact_mod_cast hJ
  have hs : ((Fintype.card J : ℝ) + 1) / r ≤ (2*(N:ℝ))^4 := by
    calc
      _ ≤ ((Fintype.card J : ℝ) + 1) / (1 / (N : ℝ)) := by gcongr
      _ ≤ (4*(N:ℝ)^3 + 1) / (1 / (N : ℝ)) := by gcongr
      _ ≤ _ := by
        rw [one_div, div_inv_eq_mul]
        have h3 : (1:ℝ) ≤ (N:ℝ)^3 := one_le_pow₀ hn
        nlinarith only [mul_le_mul_of_nonneg_right h3 hn0.le, hn0.le]
  have hhalf : 1 ≤ 2*log (2*(N:ℝ)) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h, log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2 * N by linarith)]
  have hlog := log_le_log (by positivity) hs
  rw [log_pow] at hlog
  push_cast at hlog
  apply (small_index w p hw hw1 hp hp1 hr hr1 hm).trans
  rw [show 6*r*log (2*(N:ℝ)) = r * (6*log (2*N)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog, hhalf]) hr.le

end Collision.CubeRoot
