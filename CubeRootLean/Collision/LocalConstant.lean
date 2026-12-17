module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-! Absorb the exceptional-event probability from the local block estimate (4.6). -/

@[expose] public section
namespace Collision

/-- The logarithmic cutoff simultaneously absorbs the accessible dimension and
all ordered address pairs in the exceptional-event estimate. -/
theorem exceptional_ratio (N d S : ℕ) (hd : d ≤ 2^S) :
    let m := 1 + S + Nat.clog 2 (2*N)
    (N:ℝ)^2 * d / (2:ℝ)^(2*m) ≤ 1 := by
  let a := Nat.clog 2 (2*N)
  have hN : N ≤ 2^a := (by omega : N ≤ 2*N) |>.trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hpow : N^2*d ≤ 2^(2*(1+S+a)) := by
    calc _ ≤ (2^a)^2 * 2^S := by gcongr
         _ = 2^(a*2+S) := by rw [pow_add, pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  change (N:ℝ)^2*d/(2:ℝ)^(2*(1+S+a)) ≤ 1
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hpow

/-- A local squared estimate yields the norm estimate with an absolute constant 36. -/
theorem local_constant (N d S b : ℕ) (hd : d ≤ 2^S) (hb : 0 < b) (v : ℝ) :
    let m := 1 + S + Nat.clog 2 (2*N)
    v^2 ≤ 256 * (b:ℝ)^2 * (b+4*(m:ℝ)*b) + 16 * (N:ℝ)^2 * d / (2:ℝ)^(2*m) →
    v ≤ 36 * b * √(b * (m:ℝ)) := by
  intro m h
  have he := exceptional_ratio N d S hd
  change (N:ℝ)^2*d/(2:ℝ)^(2*m) ≤ 1 at he
  have hsmall : 16 * (N:ℝ)^2 * d / (2:ℝ)^(2*m) ≤ 16 := by
    calc _ = 16 * ((N:ℝ)^2*d/(2:ℝ)^(2*m)) := by ring
         _ ≤ _ := by linarith only [he]
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (by dsimp [m]; omega : 1 ≤ m)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hprod : 1 ≤ (b:ℝ)^3*(m:ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [h, hsmall, hprod, mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (b:ℝ)^3)]

end Collision
