module

public import Collision.SharpHiddenKernel
public import Collision.SharpHiddenFlow
public import Collision.SharpHiddenRefresh
import Mathlib.Tactic

/-! # A simultaneous change of basis for one oracle cell -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset Extraction
open scoped BigOperators ComplexConjugate

noncomputable section
variable {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- The lifted refresh operator. The scalar clock is common to all evaluation
points. Only the centered part of each weight is handled by the kernel. -/
structure CellLift (w : I → Y → ℝ) (ρ m : ℝ) where
  k : I → Feature I
  k_bound : ∀ i, ‖k i‖ ^ 2 ≤ (1 - ρ^2)⁻¹
  initial : Feature I
  initial_le : ‖initial‖ ≤ 1
  initial_read : ∀ i, inner ℂ (k i) initial = 1
  warp : ℂ → (Y → Feature I) → Y → Feature I
  bound : ∀ z f, ∑ y, ‖warp z f y‖^2 ≤ Real.exp (m*z.re + ‖z‖/ρ) * ∑ y, ‖f y‖^2
  read : ∀ z f i y, inner ℂ (k i) (warp z f y) =
    ∑ a, entry (w i) z y a * inner ℂ (k i) (f a)

omit [DecidableEq Y] in
private theorem centeredSum (f : Y → Feature I) : (∑ y, (f y - mean f)) = 0 := by
  simp [mean, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Fintype.card_ne_zero]

omit [DecidableEq Y] in
private theorem centeredEnergy (f : Y → Feature I) (c : ℂ) (v : Feature I) :
    (∑ y, ‖v + c • (f y - mean f)‖ ^ 2) =
      Fintype.card Y * ‖v‖^2 + ‖c‖^2 * ∑ y, ‖f y - mean f‖^2 := by
  have hsum : (∑ y, c • (f y - mean f)) = 0 := by rw [← smul_sum, centeredSum, smul_zero]
  simp only [norm_add_sq_real, norm_smul, mul_pow, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq Y] [Fintype I] in
private theorem centerWeights (w : I → Y → ℝ) {m ρ : ℝ} (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = m) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1) :
    ∃ k : ℝ, 0 < k ∧ (ρ*m)^2+k^2 ≤ 1 ∧
    ∃ r : I → Y → ℝ, (∀ i, ∑ y, r i y^2 ≤ (Fintype.card Y:ℝ)*ρ^2) ∧
      (∀ i, ∑ y, r i y = 0) ∧ (∀ i y, k*r i y = ρ*(w i y - m)) := by
  let n : ℝ := Fintype.card Y
  have hn : 0 < n := by dsimp [n]; positivity
  have h₁ : ρ*m < 1 := (mul_le_of_le_one_right hr.le hml).trans_lt hrl
  have h₂ : 0 < 1-(ρ*m)^2 := by nlinarith [mul_pos hr hm]
  let k := √(1-(ρ*m)^2)
  have hk : 0 < k := Real.sqrt_pos.mpr h₂
  have hk₂ : k^2 = 1-(ρ*m)^2 := Real.sq_sqrt h₂.le
  let r (i : I) (y : Y) := ρ * (w i y - m) / k
  have hsum (i : I) : ∑ y, w i y = n*m := by
    have h := hw i
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff hn.ne'] at h
    exact h.trans (mul_comm _ _)
  refine ⟨k,hk,by linarith,r,?_,?_,fun i y => mul_div_cancel₀ _ hk.ne'⟩
  · intro i
    have hsq := hw₂ i
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, one_mul] at hsq
    have hc : (∑ y, (w i y-m)^2) ≤ n * k^2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_const, card_univ, nsmul_eq_mul, hsum, hk₂]
      change _ + n * m ^ 2 ≤ _
      nlinarith only [hsq, mul_nonneg (mul_nonneg hn.le (sq_nonneg m))
        (show 0 ≤ 1-ρ^2 by nlinarith)]
    simp only [r, div_pow, mul_pow, ← sum_div, ← Finset.mul_sum]
    apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (by dsimp [n]; ring)
  · intro i
    simp only [r, ← sum_div, ← Finset.mul_sum, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, hsum, n, sub_self, mul_zero, zero_div]

omit [DecidableEq Y] in
private theorem pickEval {w r : I → Y → ℝ} {ρ m k : ℝ} (R : Frame r ρ)
    (hzero : ∀ i, ∑ y, r i y = 0) (hrel : ∀ i y, k*r i y = ρ*(w i y - m))
    (f : Y → Feature I) (i : I) :
    inner ℂ (R.k i) (((k / √(Fintype.card Y : ℝ) : ℝ) : ℂ) •
        R.pick (WithLp.toLp 2 fun y => f y - mean f)) =
      (ρ : ℂ) / (Fintype.card Y : ℂ) *
        ((∑ y, w i y * inner ℂ (R.k i) (f y)) - m * ∑ y, inner ℂ (R.k i) (f y)) := by
  let n : ℝ := Fintype.card Y
  have hn : 0 < n := by dsimp [n]; positivity
  have he : ((√n : ℝ) : ℂ)^2 = Fintype.card Y := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]; simp [n]
  have he₁ : ((√n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  have hr (y : Y) : (k:ℂ) * r i y = (ρ:ℂ) * ((w i y:ℂ) - m) := by
    exact_mod_cast hrel i y
  rw [inner_smul_right, R.pick_read, Finset.mul_sum]
  let a (y : Y) := inner ℂ (R.k i) (f y)
  let b := inner ℂ (R.k i) (mean f)
  calc
    _ = ∑ y, ((ρ:ℂ) / (Fintype.card Y : ℂ) * (w i y * a y - m * a y) -
          ((k:ℂ) / (Fintype.card Y : ℂ) * b) * r i y) := by
          refine sum_congr rfl fun y _ => ?_
          simp only [a, b, inner_sub_right, Complex.ofReal_div, ← he]
          change (k:ℂ) / (√n:ℂ) * ((r i y:ℂ) / (√n:ℂ) * _) = _
          field_simp
          linear_combination (inner ℂ (R.k i) (f y)) * hr y
    _ = _ := by
          have hz : (∑ y, (r i y:ℂ)) = 0 := by exact_mod_cast hzero i
          simp only [a, sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]

/-- Build a simultaneous cell lift for any finite collection of weights
with the same positive mean and second moment at most one. -/
theorem cellLiftExists (w : I → Y → ℝ) {m ρ : ℝ} (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = m) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1) :
    Nonempty (CellLift w ρ m) := by
  obtain ⟨k,hk,hk₂,r,hr₂,hz,he⟩ := centerWeights w hm hml hr hrl hw hw₂
  obtain ⟨R⟩ := frameExists r hr hrl hr₂
  let n : ℝ := Fintype.card Y
  let Q (f : Y → Feature I) : Row Y I := WithLp.toLp 2 fun y => f y - mean f
  let h (f : Y → Feature I) := ((k/√n : ℝ) : ℂ) • R.pick (Q f)
  let a (z : ℂ) := Complex.exp ((m:ℂ)*z)
  let v (z : ℂ) (f : Y → Feature I) := mean f +
    ((1-a z)/((ρ:ℂ)*m)) • h f
  let warp (z : ℂ) (f : Y → Feature I) (y : Y) := v z f + a z • (f y - mean f)
  have hn : 0 < n := by dsimp [n]; positivity
  have hnr := Real.sqrt_pos.mpr hn
  have hnr₂ := Real.sq_sqrt hn.le
  refine ⟨⟨R.k,R.k_bound,R.initial,R.initial_le,R.initial_read,warp,?_,?_⟩⟩
  · intro z f
    let B := ‖Q f‖ / √n
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hB₂ : B^2 = (∑ y, ‖f y - mean f‖^2) / n := by
      rw [show B = ‖Q f‖ / √n from rfl, div_pow, hnr₂, PiLp.norm_sq_eq_of_L2]
    have hhn : ‖h f‖ ≤ k * B := by
      simp only [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hk.le hnr.le)]
      rw [show k * B = (k/√n) * ‖Q f‖ by dsimp [B]; ring]
      exact mul_le_mul_of_nonneg_left
        ((R.pick.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) R.pick_le))
        (by positivity)
    have hl := shearBound (mul_pos hr hm) hk.le hk₂ hB (mean f) (h f) hhn (z / ρ)
    have hq : ((ρ*m:ℝ):ℂ) * (z / ρ) = (m:ℂ)*z := by
      have hr' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [Complex.ofReal_mul]
      field_simp
    have hre : (ρ*m)*(z / ρ).re = m*z.re := by
      simpa [Complex.mul_re] using congrArg Complex.re hq
    rw [hq, hre, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul] at hl
    have ht := mul_le_mul_of_nonneg_left hl hn.le
    have heB : (∑ y, ‖f y - mean f‖^2) = n * B^2 := by rw [hB₂, mul_div_cancel₀ _ hn.ne']
    change (∑ y, ‖v z f + a z • (f y - mean f)‖^2) ≤ _
    rw [centeredEnergy, ← split_mean f]
    change n * ‖v z f‖^2 + _ ≤ _
    dsimp only [v,a]
    rw [heB]
    change _ ≤ _ * (n * B ^ 2 + n * ‖mean f‖ ^ 2)
    linarith only [ht]
  · intro z f i y
    have hp : inner ℂ (R.k i) (h f) =
        (ρ:ℂ) / (Fintype.card Y : ℂ) *
        ((∑ y, w i y * inner ℂ (R.k i) (f y)) - m * ∑ y, inner ℂ (R.k i) (f y)) :=
      pickEval R hz he f i
    have hmn : inner ℂ (R.k i) (mean f) =
        (Fintype.card Y : ℂ)⁻¹ * ∑ y, inner ℂ (R.k i) (f y) := by
      rw [Extraction.mean, ← algebraMap_smul ℂ, inner_smul_right, inner_sum]
      simp
    simp only [warp, v, inner_add_right, inner_smul_right, hp, hmn, inner_sub_right,
      entry, hw, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib, ← Finset.mul_sum,
      sum_ite_eq, mem_univ, ite_true, a]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum, mul_assoc]
    have hρ' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (Fintype.card Y:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    ring

end
end Collision.HiddenLift
