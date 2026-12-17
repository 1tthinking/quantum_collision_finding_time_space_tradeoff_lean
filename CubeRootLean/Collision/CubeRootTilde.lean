module

public import Collision.CubeRoot
import Mathlib.Tactic

/-! # Polylogarithmic overhead in both independent budgets

Write L = 1 + log (2n). If the time overhead is L^a and the loss in
the success bound is L^d, the space denominator is L^(26a + 9d).
The block length is eventually negligible even after both losses.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Asymptotics Filter
noncomputable section

def logBudget (n : ℕ) : ℝ := 1 + log (2 * (n : ℝ))

theorem logBudget_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logBudget n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_add_of_nonneg_right (log_nonneg (by linarith))

variable {T S : ℕ → ℕ} {a d : ℕ} {p C : ℝ}

/-- No extra restriction on time is needed to use the paper's range T ≤ n. -/
theorem time_tilde_le_sqrt
    (time : (fun n => (T n : ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a)) :
    ∀ᶠ n in atTop, (T n : ℝ) ≤ (n:ℝ) ^ (1/2:ℝ) ∧ T n ≤ n := by
  obtain ⟨A,hA,ht⟩ := isBigO_iff'.mp time
  filter_upwards [eventually_ge_atTop 1, ht,
    eventually_log_power hA (by norm_num : (0:ℝ) < 1/6) a] with n hn htime hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hl := zero_lt_one.trans_le (logBudget_one hn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htime
  have h : (T n:ℝ) ≤ (n:ℝ) ^ (1/2:ℝ) := by
    apply htime.trans
    rw [mul_left_comm, show (1/2:ℝ) = 1/3 + 1/6 by norm_num, rpow_add hn0]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  refine ⟨h, ?_⟩
  have h' := h.trans (rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
  rw [rpow_one] at h'
  exact_mod_cast h'

/-- All the logarithmic factors together still make the block term
smaller than half the unscaled cube root. -/
theorem block_tilde (hC : 0 < C) (k : ℕ)
    (time : (fun n => (T n : ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a)) :
    ∀ᶠ n in atTop, 2 * (C * logBudget n ^ k) * (⌈√(T n:ℝ)⌉₊:ℝ) ≤
      (n:ℝ) ^ (1/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, time_tilde_le_sqrt time,
    eventually_log_power (by positivity : 0 < 4*C) (by norm_num : (0:ℝ) < 1/12) k]
    with n hn ht hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hl := zero_lt_one.trans_le (logBudget_one hn)
  have hs : √(T n:ℝ) ≤ (n:ℝ) ^ (1/4:ℝ) := by
    apply (sqrt_le_sqrt ht.1).trans_eq
    rw [sqrt_eq_rpow, ← rpow_mul hn0.le]
    norm_num
  have hb : (⌈√(T n:ℝ)⌉₊ : ℝ) ≤ 2 * (n:ℝ) ^ (1/4:ℝ) := by
    linarith only [hs, Nat.ceil_lt_add_one (sqrt_nonneg (T n:ℝ)),
      one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/4)]
  change 4*C * logBudget n ^ k ≤ _ at hlog
  calc
    _ ≤ 2 * (C * logBudget n ^ k) * (2 * (n:ℝ) ^ (1/4:ℝ)) := by gcongr
    _ = 4*C * logBudget n ^ k * (n:ℝ) ^ (1/4:ℝ) := by ring
    _ ≤ (n:ℝ) ^ (1/12:ℝ) * (n:ℝ) ^ (1/4:ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hn0]; norm_num

variable (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))
  (time : (fun n => (T n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a))

include hp success time

theorem space_tilde_of_tradeoff (hC : 0 < C) (d : ℕ)
    (trade : ∀ᶠ n : ℕ in atTop, ((n:ℝ) * collisionSuccess (alg n))^9 ≤
      (C * logBudget n ^ d)^9 * (T n:ℝ)^26 * ((S n:ℝ) + ⌈√(T n:ℝ)⌉₊)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 9*d)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  obtain ⟨A,hA,ht⟩ := isBigO_iff'.mp time
  let D := A^26 / p^9 * C^9
  have hD : 0 < D := by unfold D; positivity
  refine isBigO_iff.mpr ⟨2*D, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht, trade, success,
    block_tilde hD (26*a + 9*d) time] with n hn htime htr hs hb
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := zero_lt_one.trans_le (logBudget_one hn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htime
  have hprob := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) * p by positivity)
    (mul_le_mul_of_nonneg_left hs hn0.le) 9
  have htime' : (T n:ℝ) ≤ A * logBudget n ^ a * (n:ℝ) ^ (1/3:ℝ) :=
    htime.trans_eq (by ring)
  have h := isolate_space hn0 hp (by positivity) (by positivity) (by positivity)
    htime' (hprob.trans htr) (by positivity)
  have hc : (A * logBudget n ^ a)^26 / p^9 * (C * logBudget n ^ d)^9 =
      D * logBudget n ^ (26*a + 9*d) := by
    unfold D
    rw [pow_add, Nat.mul_comm 26 a, Nat.mul_comm 9 d, pow_mul, pow_mul, mul_pow, mul_pow]
    ring
  rw [hc] at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith only [h, hb]

/-- Kewen's numerical success estimate, including the additive one, implies
the polylogarithmic space lower bound for polylogarithmic query overhead. -/
theorem space_tilde_of_paper (hc : 1 ≤ C) (d : ℕ)
    (paper : ∀ᶠ n in atTop, T n ≤ n →
      (n:ℝ) * collisionSuccess (alg n) ≤ C * logBudget n ^ d *
        (1 + epsilon (S n) (T n) * (T n:ℝ)^3)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 9*d)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_tradeoff alg hp success time (by linarith : 0 < 2*C) d
  filter_upwards [eventually_ge_atTop 1, eventually_queries alg hp success, paper]
    with n hn ht hpaper
  let : NeZero n := ⟨by omega⟩
  rw [mul_assoc 2 C]
  exact ninth_power_of_paper (alg n) ht
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (logBudget_one hn))) hpaper

theorem space_tilde_of_changes (hc : 1 ≤ C) (d : ℕ)
    (change : ∀ᶠ n in atTop, HasChanges (alg n) (C * logBudget n ^ d)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 27*d)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  have hc' := zero_lt_one.trans_le hc
  rw [show 27*d = 9*(3*d) by ring]
  apply space_tilde_of_tradeoff alg hp success time (by positivity : 0 < 2048*C^3) (3*d)
  filter_upwards [eventually_ge_atTop 1, eventually_queries alg hp success, change]
    with n hn ht hchange
  let : NeZero n := ⟨by omega⟩
  rw [Nat.mul_comm 3 d, pow_mul, mul_assoc 2048, ← mul_pow]
  exact tradeoff_of_changes (alg n) ht
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (logBudget_one hn))) hchange

theorem space_tilde_of_fits (hc : 1 ≤ C) (d : ℕ)
    (fits : ∀ᶠ n in atTop, HasFits (alg n) (C * logBudget n ^ d)
      (64*C * logBudget n ^ (d+1))) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 27*(d+1))) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_changes alg hp success time (by linarith : 1 ≤ 64*C) (d+1)
  filter_upwards [eventually_ge_atTop 1, eventually_queries alg hp success, fits,
    time_tilde_le_sqrt time] with n hn ht hfits htn
  let : NeZero n := ⟨by omega⟩
  have hc' := zero_lt_one.trans_le hc
  have hl := zero_lt_one.trans_le (logBudget_one hn)
  exact changes_of_fits (alg n) ht htn.2
    (by positivity : 0 ≤ C * logBudget n ^ d)
    (by unfold logBudget; rw [pow_succ]; exact le_of_eq (by ring)) hfits

end
end Collision.CubeRoot
