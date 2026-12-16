module

public import Collision.LocalConstant
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical estimates for the two regimes of the one-address cross-cut bound.
The last block may use fewer slots than the chosen block length. -/

@[expose] public section
namespace Collision

private theorem cross_large {a s t : ℝ} (ha : 0 < a) (hs : 1 ≤ s) (hsa : s ≤ a)
    (ht : 0 ≤ t) (E l r : ℝ) (hl : l ≤ s) (hr : r ≤ 4*s) :
    let δ := 1/(4*a)
    let u := 4*(2*s+1)/a
    E ≤ 2*(32768*a^3*s + (4/δ)*(4*a^2)*(2*(l + 16*t*δ*√((Real.exp 1-1)*u) + 2*t*δ*u) + r)) →
    E ≤ 90000*a^2*(a*s + t*√(s/a)) := by
  intro δ u he
  let x := s/a
  have hx : 0 ≤ x := div_nonneg (by linarith) ha.le
  have hx1 : x ≤ 1 := (div_le_one ha).2 hsa
  have hxroot : x ≤ √x := by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x, mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hu : u ≤ 12*x := by dsimp [u,x]; rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ ha.le; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv : √((Real.exp 1-1)*u) ≤ 5*√x := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three] : Real.exp 1-1 ≤ 2) hu0
    nlinarith only [e, hu, Real.sq_sqrt hx, hx]
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have inner : 2*(l + 16*t*δ*√((Real.exp 1-1)*u) + 2*t*δ*u) + r ≤
      6*s + 208*t*δ*√x := by
    have huv := hu.trans (mul_le_mul_of_nonneg_left hxroot (by norm_num : (0:ℝ) ≤ 12))
    nlinarith only [hl, hr, mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16*t*δ),
      mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 2*t*δ)]
  have e : (4/δ)*(4*a^2) = 64*a^3 := by dsimp [δ]; field_simp; ring
  rw [e] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left inner (by positivity : 0 ≤ 64*a^3)) _) (by norm_num : (0:ℝ) ≤ 2))
  have e' : 2*(32768*a^3*s + 64*a^3*(6*s+208*t*δ*√x)) =
      66304*a^3*s + 6656*a^2*t*√x := by dsimp [δ]; field_simp; ring
  rw [e'] at he'
  nlinarith only [he', show 0 ≤ a^3*s by positivity, show 0 ≤ a^2*t*√x by positivity]

private theorem scaled_root (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    a^2 * √(s/a) = a * √(a*s) := by
  rw [Real.sqrt_div hs, Real.sqrt_mul ha.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr ha)]
  nlinarith only [show √s * (√a)^2 = √s * a by rw [Real.sq_sqrt ha.le]]

/-- Reduce the raw estimates to one block norm, allowing a shortened last block. -/
theorem cross_constant (N d S b B t T : ℕ) (hd0 : 0 < d) (hd : d ≤ 2^S) (hb : 0 < b)
    (hbB : b ≤ B) (ht : t ≤ T) (E : ℝ) :
    let m := 1+S+Nat.clog 2 (2*N)
    let δ : ℝ := 1/(4*b)
    let u : ℝ := 4*(2*(m:ℝ)+1)/b
    E ≤ 16*(b:ℝ)^2*t →
    E ≤ 2*(32768*(b:ℝ)^3*m + (4/δ)*(4*(b:ℝ)^2)*
      (2*(Real.log d + 16*t*δ*√((Real.exp 1-1)*u) + 2*t*δ*u) +
        4*(N:ℝ)*d/(2:ℝ)^(2*m))) →
    √E ≤ 300*B*√(B*(m:ℝ) + ((T:ℝ)+1)*√((m:ℝ)/B)) := by
  intro m δ u simple refined
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hB : (0:ℝ) < B := by exact_mod_cast lt_of_lt_of_le hb hbB
  have hle : (b:ℝ) ≤ B := by exact_mod_cast hbB
  have hτ : (t:ℝ) ≤ T+1 := by exact_mod_cast (by omega : t ≤ T+1)
  have hs : (1:ℝ) ≤ m := by exact_mod_cast (by dsimp [m]; omega : 1 ≤ m)
  have hs0 : (0:ℝ) ≤ m := hs.trans' zero_le_one
  have hsq : E ≤ 90000*(b:ℝ)^2*(b*(m:ℝ) + t*√((m:ℝ)/b)) := by
    by_cases hba : (m:ℝ) ≤ b
    · apply cross_large hb' hs hba (Nat.cast_nonneg t) E (Real.log d)
        (4*(N:ℝ)*d/(2:ℝ)^(2*m)) _ _ refined
      · have ld := Real.log_le_log (by exact_mod_cast hd0 : (0:ℝ) < d) (by exact_mod_cast hd : (d:ℝ) ≤ (2:ℝ)^S)
        rw [Real.log_pow] at ld
        have ls : (S:ℝ) ≤ m := by exact_mod_cast (by dsimp [m]; omega : S ≤ m)
        linarith only [ld, ls, mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1) (Nat.cast_nonneg S)]
      · have hx := exceptional_ratio N d S hd
        change (N:ℝ)^2*d/(2:ℝ)^(2*m) ≤ 1 at hx
        have hn : (N:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N
        have hnd : (N:ℝ)*d/(2:ℝ)^(2*m) ≤ 1 := (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg d)) (by positivity)).trans hx
        calc _ = 4 * ((N:ℝ)*d/(2:ℝ)^(2*m)) := by ring
             _ ≤ 4 * m := mul_le_mul_of_nonneg_left (hnd.trans hs) (by norm_num)
    · have hr : (1:ℝ) ≤ √((m:ℝ)/b) := Real.one_le_sqrt.mpr ((one_le_div hb').mpr (le_of_not_ge hba))
      have h₁ := mul_le_mul_of_nonneg_left hr (show 0 ≤ (b:ℝ)^2*t by positivity)
      nlinarith only [simple, h₁, show 0 ≤ (b:ℝ)^3*m by positivity, show 0 ≤ (b:ℝ)^2*t by positivity]
  have mono : (b:ℝ)^2*(b*m + t*√((m:ℝ)/b)) ≤
      (B:ℝ)^2*(B*m + ((T:ℝ)+1)*√((m:ℝ)/B)) := by
    rw [mul_add, mul_add, mul_left_comm _ (t:ℝ), mul_left_comm _ ((T:ℝ)+1),
      scaled_root _ _ hb' hs0, scaled_root _ _ hB hs0]
    gcongr
  have hh := hsq.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left mono (by norm_num : (0:ℝ) ≤ 90000))
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hh]

end Collision
