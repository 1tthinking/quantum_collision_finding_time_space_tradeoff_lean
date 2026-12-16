module

public import Collision.Uniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Round the mean of a nonnegative dual weight into sixteen bins. In the
plane of the constant and centered components, rounding towards the constant
vector preserves nonnegativity and loses less than half a percent. -/
@[expose] public section
namespace Collision.HiddenLift
open Finset Real
open scoped BigOperators
noncomputable section

def binAngle (j : Fin 16) : ℝ := ((j:ℝ) + 1) * π / 32
def binMean (j : Fin 16) : ℝ := sin (binAngle j)

theorem binAngle_pos (j : Fin 16) : 0 < binAngle j := by unfold binAngle; positivity

theorem binAngle_le (j : Fin 16) : binAngle j ≤ π/2 := by
  have hj : (j:ℝ) ≤ 15 := by exact_mod_cast (show (j:ℕ) ≤ 15 by omega)
  unfold binAngle
  nlinarith [mul_le_mul_of_nonneg_right hj pi_pos.le]

theorem binMean_pos (j : Fin 16) : 0 < binMean j :=
  sin_pos_of_pos_of_lt_pi (binAngle_pos j) (by linarith [binAngle_le j, pi_pos])

theorem binMean_le (j : Fin 16) : binMean j ≤ 1 := sin_le_one _

private theorem angle_cover (θ : ℝ) (ht : 0 ≤ θ) (h : θ < π/2) :
    ∃ j, θ ≤ binAngle j ∧ binAngle j - θ ≤ π/32 := by
  let y := 32*θ/π
  have hy : 0 ≤ y := by unfold y; positivity
  have hu : y < 16 := by
    unfold y
    rw [div_lt_iff₀ pi_pos]
    linarith
  let j : Fin 16 := ⟨⌊y⌋₊, by exact_mod_cast (Nat.floor_le hy).trans_lt hu⟩
  have ha : (j:ℝ)*π ≤ 32*θ := (le_div_iff₀ pi_pos).mp (Nat.floor_le hy)
  have hb : 32*θ < ((j:ℝ)+1)*π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one y)
  exact ⟨j, by unfold binAngle; linarith, by unfold binAngle; linarith⟩

variable {Y : Type} [Fintype Y] [Nonempty Y]

private theorem normalized_round (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y)
    (hv2 : (𝔼 y, v y^2) = 1) :
    ∃ (j : Fin 16) (w : Y → ℝ), (∀ y, 0 ≤ w y) ∧ (𝔼 y, w y) = binMean j ∧
      (𝔼 y, w y^2) ≤ 1 ∧ 0.995 ≤ 𝔼 y, w y * v y := by
  let m := 𝔼 y, v y
  have hm : 0 ≤ m := expect_nonneg fun y _ => hv y
  have hm1 : m ≤ 1 := by
    have he : 0 ≤ 𝔼 y, (v y ^ 2 - 2*v y + 1) :=
      expect_nonneg fun y _ => by nlinarith [sq_nonneg (v y - 1)]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, hv2] at he
    unfold m
    linarith
  let θ := arcsin m
  have hs : sin θ = m := sin_arcsin (by linarith) hm1
  have ht : 0 ≤ θ := arcsin_nonneg.mpr hm
  rcases (arcsin_le_pi_div_two m).eq_or_lt with ht'|ht'
  · have hm' : m = 1 := by rw [← hs, show θ = π/2 from ht', sin_pi_div_two]
    refine ⟨15, fun _ => 1, fun _ => zero_le_one, ?_, by simp, ?_⟩
    · have h15 : binAngle 15 = π/2 := by norm_num [binAngle]; ring
      simp [binMean,h15]
    · simp only [one_mul]
      change 0.995 ≤ m
      linarith
  obtain ⟨j,hj,hj'⟩ := angle_cover θ ht ht'
  let φ := binAngle j
  have hφ : φ ≤ π/2 := binAngle_le j
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht'⟩
  have hc' : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, binAngle_pos j],hφ⟩
  let k := cos φ / cos θ
  have hk : 0 ≤ k := div_nonneg hc' hc.le
  have hkc : k * cos θ = cos φ := div_mul_cancel₀ _ hc.ne'
  have hk' : k*m ≤ sin φ := by
    have hsin := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (show θ ≤ φ from hj))
      (show φ - θ ≤ π by linarith [pi_pos])
    rw [sin_sub, hs] at hsin
    apply (mul_le_mul_iff_left₀ hc).mp
    rw [mul_right_comm, hkc]
    linarith
  let u y := v y - m
  have hu : (𝔼 y, u y) = 0 := by
    unfold u
    rw [expect_sub_distrib, Fintype.expect_const]
    exact sub_self _
  have hu2 : (𝔼 y, u y ^ 2) = cos θ ^ 2 := by
    have he y : u y ^ 2 = v y ^ 2 - (2*m)*v y + m^2 := by unfold u; ring
    simp only [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, hv2, Fintype.expect_const]
    have ht2 := sin_sq_add_cos_sq θ
    rw [hs] at ht2
    change 1 - 2*m*m + m^2 = _
    linarith
  have huv : (𝔼 y, u y * v y) = cos θ ^ 2 := by
    have he y : u y * v y = u y ^ 2 + m * u y := by unfold u; ring
    simp only [he, expect_add_distrib, ← mul_expect, hu2, hu, mul_zero, add_zero]
  let w y := sin φ + k * u y
  refine ⟨j,w,?_,?_,?_,?_⟩
  · intro y
    unfold w u
    nlinarith only [hk',mul_nonneg hk (hv y)]
  · simp only [w, expect_add_distrib, Fintype.expect_const, ← mul_expect, hu, mul_zero, add_zero]
    rfl
  · have he y : w y ^ 2 = sin φ ^ 2 + (2*sin φ*k)*u y + k^2 * u y^2 := by unfold w; ring
    simp only [he, expect_add_distrib, ← mul_expect, Fintype.expect_const, hu, hu2, mul_zero, add_zero]
    rw [← mul_pow, hkc, sin_sq_add_cos_sq]
  · have he y : w y * v y = sin φ * v y + k * (u y * v y) := by unfold w; ring
    simp only [he, expect_add_distrib, ← mul_expect, huv]
    change 0.995 ≤ sin φ * m + k * cos θ ^ 2
    rw [sq, ← mul_assoc, hkc, ← hs, add_comm, ← cos_sub]
    have hh : 0 ≤ φ - θ := sub_nonneg.mpr hj
    have hh' : φ - θ ≤ 0.1 := by change φ - θ ≤ π/32 at hj'; linarith [pi_lt_d4]
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith only [pow_le_pow_left₀ hh hh' 2]

theorem roundWeight (a : Y → ℝ) (ha : ∀ y, 0 ≤ a y) :
    ∃ (j : Fin 16) (w : Y → ℝ), (∀ y, 0 ≤ w y) ∧ (𝔼 y, w y) = binMean j ∧
      (𝔼 y, w y^2) ≤ 1 ∧ 0.995 * √(𝔼 y, a y^2) ≤ 𝔼 y, w y * a y := by
  let r := √(𝔼 y, a y^2)
  have hr : 0 ≤ r := sqrt_nonneg _
  rcases hr.eq_or_lt with h|h
  · refine ⟨15, fun _ => 1, fun _ => zero_le_one, ?_, by simp, ?_⟩
    · have h15 : binAngle 15 = π/2 := by norm_num [binAngle]; ring
      simp [binMean,h15]
    · rw [← show 0 = √(𝔼 y, a y^2) from h, mul_zero]
      exact expect_nonneg fun y _ => by simpa using ha y
  let v y := a y / r
  have hv y : 0 ≤ v y := div_nonneg (ha y) h.le
  have hv2 : (𝔼 y, v y^2) = 1 := by
    simp only [v, div_pow, ← expect_div]
    exact (div_eq_iff (pow_ne_zero 2 h.ne')).mpr (by
      rw [one_mul]
      exact (sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)).symm)
  obtain ⟨j,w,h₁,h₂,h₃,h₄⟩ := normalized_round v hv hv2
  refine ⟨j,w,h₁,h₂,h₃,?_⟩
  have he y : w y * v y * r = w y * a y := by
    unfold v
    rw [mul_assoc, div_mul_cancel₀ _ h.ne']
  simpa only [expect_mul, he] using mul_le_mul_of_nonneg_right h₄ h.le

end
end Collision.HiddenLift
