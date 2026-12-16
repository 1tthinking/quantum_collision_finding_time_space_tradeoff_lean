module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The numerical part of Theorem 3.1 for pairs. The input to the proof is the
block estimate (5.10), with a shorter final block padded by skipped queries. -/

@[expose] public section

namespace Collision

/-- Summing a fixed-length block estimate, including a possibly short last block. -/
private theorem sumBlocks (g : ℕ → ℝ) (T b : ℕ) (K : ℝ)
    (hb : 0 < b) (hbT : b ≤ T) (hK : 0 ≤ K) (hzero : g 0 = 0)
    (step : ∀ t < T, g (min T (t + b)) ≤ g t + b * K) :
    g T ≤ 2 * (T : ℝ) * K := by
  have partialSum (j : ℕ) : g (min T (j * b)) ≤ ((j * b : ℕ) : ℝ) * K := by
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_add, add_mul]
      by_cases h : j * b < T
      · rw [min_eq_right h.le] at ih
        exact (step _ h).trans (add_le_add_left ih _)
      · rw [min_eq_left (by omega : T ≤ j * b)] at ih
        rw [min_eq_left (by omega : T ≤ j * b + b)]
        exact ih.trans (le_add_of_nonneg_right (by positivity))
  let j := T / b + 1
  have hcover : T ≤ j * b := by
    have hm := Nat.mod_lt T hb
    have hd := Nat.div_add_mod T b
    dsimp [j]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (T / b) b]
    omega
  have hlength : j * b ≤ 2 * T := by
    dsimp [j]
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self T b
    omega
  have h := partialSum j
  rw [min_eq_left hcover] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlength) hK)

/-- The scale `y` is the cube root of `τs`. Rounding `τ / y` down gives
an admissible block length and a per-query increment bounded by `2y`. -/
private theorem chooseBlock {T : ℕ} {τ s y : ℝ} (hT : 0 < T)
    (hτ : τ = T + 1) (hs : 1 ≤ s) (hy : 0 < y) (hcube : y ^ 3 = τ * s)
    (hsmall : y ^ 2 ≤ τ) :
    ∃ b : ℕ, 0 < b ∧ b ≤ T ∧ (b : ℝ) * s ≤ τ ∧
      Real.sqrt (b * s + τ * Real.sqrt (s / b)) ≤ 2 * y := by
  have hτone : 1 < τ := by rw [hτ]; exact_mod_cast (show 1 < T + 1 by omega)
  have hτpos : 0 < τ := zero_lt_one.trans hτone
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hyone : 1 < y := by
    by_contra! h
    have hpow : y ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hs hτpos.le]
  have hyτ : y ≤ τ := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hyone.le)]
  let b := ⌊τ / y⌋₊
  have hb1 : 1 ≤ b := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hy).mpr (by simpa using hyτ))
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hby : (b : ℝ) * y ≤ τ := (le_div_iff₀ hy).mp (Nat.floor_le (by positivity))
  have hbτ : (b : ℝ) < τ := by nlinarith [mul_pos (lt_of_lt_of_le zero_lt_one hb1') (sub_pos.mpr hyone)]
  have hbT : b ≤ T := by
    rw [hτ] at hbτ
    exact Nat.le_of_lt_succ (by exact_mod_cast hbτ)
  have hbs : (b : ℝ) * s ≤ y ^ 2 := by
    apply (mul_le_mul_iff_right₀ hy).mp
    nlinarith [mul_le_mul_of_nonneg_right hby (zero_le_one.trans hs)]
  have hround : τ ≤ 2 * (b : ℝ) * y := by
    have h := Nat.lt_floor_add_one (τ / y)
    change τ / y < (b : ℝ) + 1 at h
    have := (div_lt_iff₀ hy).mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1') hy.le]
  let z := Real.sqrt (s / b)
  have hbpos : 0 < (b : ℝ) := zero_lt_one.trans_le hb1'
  have hz : z ^ 2 * (b : ℝ) = s := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ s / (b : ℝ)), div_mul_cancel₀ _ hbpos.ne']
  have hzbound : τ * z ^ 2 ≤ 2 * y * s := by
    calc τ * z ^ 2 ≤ (2 * (b : ℝ) * y) * z ^ 2 := by gcongr
         _ = 2 * y * (z ^ 2 * (b : ℝ)) := by ring
         _ = 2 * y * s := by rw [hz]
  have hroot : τ * z ≤ 2 * y ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc (τ * z) ^ 2 = τ * (τ * z ^ 2) := by ring
         _ ≤ τ * (2 * y * s) := mul_le_mul_of_nonneg_left hzbound (by positivity)
         _ = 2 * y * (τ * s) := by ring
         _ ≤ (2 * y ^ 2) ^ 2 := by rw [← hcube]; nlinarith [sq_nonneg (y ^ 2)]
  refine ⟨b, hb1, hbT, hbs.trans hsmall, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  change (b : ℝ) * s + τ * z ≤ (2 * y) ^ 2
  nlinarith [sq_nonneg y]

/-- From the cubic query bound and the padded pair-block recurrence (5.10),
derive both branches of the database moment estimate, with an explicit constant.
Here `s` is the enlarged memory parameter in Theorem 3.1. -/
theorem squaredMomentBound (g : ℕ → ℝ) (T : ℕ) (s A : ℝ)
    (hs : 1 ≤ s) (hA : 1 ≤ A) (hzero : g 0 = 0) (hg : 0 ≤ g T)
    (cubic : g T ^ 2 ≤ A * ((T : ℝ) + 1) ^ 3)
    (step : s ^ 2 < (T : ℝ) + 1 → ∀ b : ℕ, 0 < b → b ≤ T → (b : ℝ) * s ≤ (T : ℝ) + 1 →
      ∀ t < T, g (min T (t + b)) ≤ g t + A * b *
        Real.sqrt (b * s + ((T : ℝ) + 1) * Real.sqrt (s / b))) :
    g T ^ 2 ≤ 16 * A ^ 2 * min (((T : ℝ) + 1) ^ 3)
      (((T : ℝ) + 1) ^ (8 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) := by
  let τ : ℝ := T + 1
  let y : ℝ := (τ * s) ^ (1 / 3 : ℝ)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hcube : y ^ 3 = τ * s := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hscale : τ ^ 2 * y ^ 2 = τ ^ (8 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [Real.mul_rpow hτ.le hspos.le, ← mul_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_add hτ]
    norm_num
  change g T ^ 2 ≤ 16 * A ^ 2 * min (τ ^ 3) (τ ^ (8 / 3 : ℝ) * s ^ (2 / 3 : ℝ))
  rw [← hscale, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16 * A ^ 2)]
  have hconst : A ≤ 16 * A ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A by linarith)]
  have hcubic := cubic.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  refine le_min hcubic ?_
  by_cases hlarge : τ ≤ y ^ 2
  · apply hcubic.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc τ ^ 3 = τ ^ 2 * τ := by ring
         _ ≤ τ ^ 2 * y ^ 2 := by gcongr
  · by_cases hz : T = 0
    · rw [hz, hzero, zero_pow (by decide : 2 ≠ 0)]; positivity
    obtain ⟨b, hb, hbT, hbs, hroot⟩ := chooseBlock (Nat.pos_of_ne_zero hz) rfl hs hy hcube (le_of_not_ge hlarge)
    have hsmall : s ^ 2 < τ := by
      have hpow : (y ^ 2) ^ 3 < τ ^ 3 := by gcongr; exact lt_of_not_ge hlarge
      have heq : (y ^ 2) ^ 3 = τ ^ 2 * s ^ 2 := by
        calc (y ^ 2) ^ 3 = (y ^ 3) ^ 2 := by ring
             _ = _ := by rw [hcube]; ring
      apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hτ)).mp
      nlinarith only [heq, hpow]
    have hstep (t : ℕ) (ht : t < T) : g (min T (t + b)) ≤ g t + b * (A * (2 * y)) := by
      apply (step hsmall b hb hbT hbs t ht).trans
      apply add_le_add_right
      calc A * (b : ℝ) * _ ≤ A * b * (2 * y) := by gcongr
           _ = b * (A * (2 * y)) := by ring
    have hsum := sumBlocks g T b (A * (2 * y)) hb hbT (by positivity) hzero hstep
    have hfinal : g T ≤ 4 * A * τ * y := hsum.trans (by dsimp [τ]; nlinarith [mul_nonneg (show 0 ≤ A by linarith) hy.le])
    calc g T ^ 2 ≤ (4 * A * τ * y) ^ 2 := by gcongr
         _ = 16 * A ^ 2 * (τ ^ 2 * y ^ 2) := by ring

/-- When the domain has at most `T` addresses, the elementary two-address
bound `16N²` from (3.9) already implies both time bounds. -/
theorem momentBound_of_domainCap (N T : ℕ) (m s : ℝ) (hs : 1 ≤ s) (hN : N ≤ T)
    (cap : m ≤ 16 * (N : ℝ) ^ 2) :
    m ≤ 16 * min (((T : ℝ) + 1) ^ 3)
      (((T : ℝ) + 1) ^ (8 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) := by
  let τ : ℝ := T + 1
  have hτ : 1 ≤ τ := by dsimp [τ]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hle : (N : ℝ) ≤ τ := by dsimp [τ]; linarith [(Nat.cast_le (α := ℝ)).mpr hN]
  have hsq : (N : ℝ) ^ 2 ≤ τ ^ 2 := by gcongr
  apply cap.trans (mul_le_mul_of_nonneg_left (le_min _ _) (by norm_num))
  · calc (N : ℝ) ^ 2 ≤ τ ^ 2 := hsq
         _ = τ ^ 2 * 1 := by ring
         _ ≤ τ ^ 2 * τ := by gcongr
         _ = τ ^ 3 := by ring
  · calc (N : ℝ) ^ 2 ≤ τ ^ 2 := hsq
         _ = τ ^ (2 : ℝ) := by norm_num
         _ ≤ τ ^ (8 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
         _ ≤ τ ^ (8 / 3 : ℝ) * s ^ (2 / 3 : ℝ) := le_mul_of_one_le_right (by positivity)
           (Real.one_le_rpow hs (by norm_num))

end Collision
