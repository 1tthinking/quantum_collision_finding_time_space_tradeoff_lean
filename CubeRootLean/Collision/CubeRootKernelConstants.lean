module

public import Collision.CubeRootTilde
import Mathlib.Tactic

/-! # A single logarithmic window for all partners

With L = 1 + log (2N) use tolerance exp (-L). The sum of the squared
tolerances costs at most one, even with N separate partners.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Finset
noncomputable section

def partnerConstant (n : ℕ) := 10^9 * logBudget n ^ 4

def correction (l d : ℝ) :=
  8 * (4*l*exp 1)^2 * ((1 + 16*((1 + log (max (6/exp (-l)) 1))*exp 1)^2) *
      (72*d + exp (-l)^2)) +
    2 * (2 * ((4*l*exp 1)^2 * (36*d) + (24*exp 1*l^2*exp (-l))^2 * 64))

theorem correction_le {l d : ℝ} (hl : 1 ≤ l) (hd : 0 ≤ d) :
    correction l d ≤ 10^9 * l^4 * (d + exp (-l)^2) := by
  have hl0 := zero_lt_one.trans_le hl
  have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  have hx : 1 ≤ 6/exp (-l) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl0.le)]
  have hg : 1 + log (max (6/exp (-l)) 1) ≤ 7*l := by
    rw [max_eq_left hx, log_div (by norm_num) (exp_pos _).ne', log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hg0 : 0 ≤ log (max (6/exp (-l)) 1) := log_nonneg (le_max_right _ _)
  have h1 : (4*l*exp 1)^2 ≤ 144*l^2 := by
    calc
      _ ≤ (4*l*3)^2 := by gcongr
      _ = _ := by ring
  have h2 : 1 + 16*((1 + log (max (6/exp (-l)) 1))*exp 1)^2 ≤ 7057*l^2 := by
    calc
      _ ≤ l^2 + 16*(7*l*3)^2 := by
        have h := one_le_pow₀ (n := 2) hl
        gcongr
      _ = _ := by ring
  have h3 : (24*exp 1*l^2*exp (-l))^2 ≤ (72*l^2*exp (-l))^2 := by
    have : 24 * exp 1 ≤ 72 := by linarith
    gcongr
  unfold correction
  have h4 : (4*l*exp 1)^2 ≤ 144*l^4 := h1.trans (by gcongr; norm_num)
  calc
    _ ≤ 8 * (144*l^2) * ((7057*l^2) * (72*d + exp (-l)^2)) +
        2 * (2 * ((144*l^4) * (36*d) + (72*l^2*exp (-l))^2 * 64)) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right h4 (by positivity))
            (mul_le_mul_of_nonneg_right h3 (by positivity))) (by norm_num)) (by norm_num))
    _ ≤ _ := by
      linarith only [show 0 ≤ l^4*d by positivity, show 0 ≤ l^4*exp (-l)^2 by positivity]

variable {n : ℕ}

theorem partnerConstant_bounds (hn : 1 ≤ n) :
    8 ≤ partnerConstant n ∧ (4*logBudget n*exp 1)^2 ≤ partnerConstant n := by
  have hl := logBudget_one hn
  have hl0 := zero_lt_one.trans_le hl
  have he : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  unfold partnerConstant
  constructor
  · linarith only [one_le_pow₀ (n := 4) hl]
  calc
    _ ≤ (4*logBudget n*3)^2 := by gcongr
    _ = 144 * logBudget n ^ 2 := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem correction_sum {κ : Type} [Fintype κ] (hn : 1 ≤ n) (hk : Fintype.card κ ≤ n)
    (d : κ → ℝ) (hd : ∀ k, 0 ≤ d k) :
    ∑ k, correction (logBudget n) (d k) ≤ partnerConstant n * ((∑ k, d k) + 1) := by
  have h := logBudget_one hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : exp (logBudget n) ≥ n := by
    unfold logBudget
    rw [exp_add, exp_log (by positivity)]
    linarith only [hn', mul_le_mul_of_nonneg_right (add_one_le_exp 1) (Nat.cast_nonneg n)]
  have ht : (Fintype.card κ : ℝ) * exp (-logBudget n)^2 ≤ 1 := by
    rw [exp_neg, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact (show (Fintype.card κ : ℝ) ≤ n by exact_mod_cast hk).trans
      (hl.trans (le_self_pow₀ (hn'.trans hl) (by decide)))
  apply (sum_le_sum (s := univ) fun k _ => correction_le h (hd k)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by positivity)

end
end Collision.CubeRoot.Kernel
