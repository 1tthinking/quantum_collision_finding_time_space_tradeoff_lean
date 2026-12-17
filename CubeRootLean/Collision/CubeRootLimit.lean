module

public import Collision.CubeRootTradeoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The space exponent at nearly optimal query complexity

In the ninth-power bound the time factor loses 26 times the excess
query exponent. Reserve one more such increment for all logarithms
and constants, then absorb the additive block length.
-/

@[expose] public section
namespace Collision.CubeRoot
open Filter Real

theorem eventually_log_power {D a : ℝ} (hD : 0 < D) (ha : 0 < a) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, D * (1 + log (2 * (n : ℝ))) ^ d ≤ (n : ℝ) ^ a := by
  apply Filter.Eventually.natCast_atTop (p := fun x : ℝ => D * (1 + log (2 * x)) ^ d ≤ x ^ a)
  have h := (isLittleO_log_rpow_rpow_atTop (d : ℝ) ha).const_mul_left (D * 2 ^ d)
  filter_upwards [h.bound zero_lt_one, eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (1 + log 2)] with x hpow hx hlog
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl := log_nonneg (show 1 ≤ 2 * x by linarith)
  rw [rpow_natCast, one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x ^ a)] at hpow
  calc
    _ ≤ D * (2 * log x) ^ d := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply pow_le_pow_left₀ (by positivity)
      rw [log_mul (by norm_num) hx0.ne']
      linarith
    _ = D * 2 ^ d * log x ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := (le_abs_self _).trans hpow

/-- For small exponent losses, the square-root query block fits inside
twice the power left after the time and logarithmic losses. -/
private theorem block_power {n a : ℝ} {T : ℕ} (hn : 1 ≤ n) (ha : a ≤ 1 / 300)
    (ht : (T : ℝ) ≤ n ^ (1 / 3 + a : ℝ)) :
    (⌈√(T : ℝ)⌉₊ : ℝ) ≤ 2 * n ^ (1 / 3 - 27 * a : ℝ) := by
  have hroot : √(T : ℝ) ≤ n ^ (1 / 3 - 27 * a : ℝ) := by
    apply (Real.sqrt_le_sqrt ht).trans
    rw [sqrt_eq_rpow, ← rpow_mul (zero_le_one.trans hn)]
    exact rpow_le_rpow_of_exponent_le hn (by linarith)
  linarith only [hroot, Nat.ceil_lt_add_one (Real.sqrt_nonneg (T : ℝ)),
    one_le_rpow hn (by linarith : (0 : ℝ) ≤ 1 / 3 - 27 * a)]

/-- For each positive loss δ, the threshold in n can be chosen before
the query and space budgets and the algorithm. This yields the implication
`T = n^(1/3+o(1)) → S ≥ n^(1/3-o(1))` from a uniform tradeoff. -/
theorem eventually_space_of_tradeoff {p C δ : ℝ} (hp : 0 < p) (hc : 0 < C)
    (d : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S T : ℕ, 1 ≤ T →
      (T : ℝ) ≤ (n : ℝ) ^ (1 / 3 + δ / 100 : ℝ) →
      ∀ A : Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) T S,
        p ≤ collisionSuccess A →
        ((n : ℝ) * collisionSuccess A)^9 ≤
          (C * (1 + log (2 * (n : ℝ)))^d)^9 * (T : ℝ)^26 * ((S : ℝ) + ⌈√(T : ℝ)⌉₊) →
        (n : ℝ) ^ (1 / 3 - δ : ℝ) ≤ (S : ℝ) := by
  let a := δ / 100
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [eventually_ge_atTop 2,
    eventually_log_power (by positivity : 0 < 4 * C^9 / p^9) ha (d * 9)]
    with n hn hlog
  intro S T hT htime A hsuccess htrade
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  by_cases hlarge : 1 / 3 ≤ δ
  · apply (rpow_le_one_of_one_le_of_nonpos hn' (sub_nonpos.mpr hlarge)).trans
    have hcard : n ≤ 2 ^ S := by simpa using A.card_le_two_pow hT
    have : 1 ≤ S := by
      by_contra! h
      rw [show S = 0 by omega, pow_zero] at hcard
      omega
    exact_mod_cast this
  have hb := block_power (a := a) hn' (by unfold a; linarith) htime
  let L := C * (1 + log (2 * (n : ℝ))) ^ d
  have hl : 0 ≤ L := by
    have := log_nonneg (show 1 ≤ 2 * (n : ℝ) by linarith)
    unfold L
    positivity
  have ht : (T : ℝ) ≤ (n : ℝ) ^ a * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hn0, add_comm a]
    exact htime
  have hprob := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) * p by positivity)
    (mul_le_mul_of_nonneg_left hsuccess hn0.le) 9
  have hs := isolate_space hn0 hp (by positivity) (by positivity) (by positivity)
    ht (hprob.trans htrade) hl
  have hcoef : 4 * (((n : ℝ) ^ a)^26 / p^9 * L^9) ≤ (n : ℝ) ^ (27 * a) := by
    calc
      _ = ((n : ℝ) ^ a)^26 * (4 * C^9 / p^9 * (1 + log (2 * (n : ℝ)))^(d * 9)) := by
        unfold L
        rw [pow_mul, mul_pow]
        ring
      _ ≤ ((n : ℝ) ^ a)^26 * (n : ℝ) ^ a := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
        congr 1
        ring
  have htight : 4 * (n : ℝ) ^ (1 / 3 - 27 * a : ℝ) ≤ (S : ℝ) + ⌈√(T : ℝ)⌉₊ := by
    apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) ^ (27 * a) by positivity)).mp
    calc
      _ = 4 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [mul_left_comm, ← rpow_add hn0, add_sub_cancel]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 4 by norm_num)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (by positivity))
  apply (rpow_le_rpow_of_exponent_le hn'
    (show 1 / 3 - δ ≤ 1 / 3 - 27 * a by unfold a; linarith)).trans
  linarith only [htight, hb, show 0 ≤ (n : ℝ) ^ (1 / 3 - 27 * a : ℝ) by positivity]

end Collision.CubeRoot
