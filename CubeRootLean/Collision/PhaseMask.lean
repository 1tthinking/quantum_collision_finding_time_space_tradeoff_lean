module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Tactic

/-! # The phase mask of Lemma 5.4

The law has an atom of mass `δ` at zero and a continuous part on the unit circle.
Its expectation reproduces the value of every entire function at `c`. In particular,
repeated visits to one address have exactly the same mean amplitude multiplier as
visits to fresh addresses. -/

@[expose] public section

namespace Collision.PhaseMask

open Metric Complex Real
open scoped BigOperators

noncomputable section

/-- Expected value for the mixture of the erasure atom and the circle density. -/
def average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c δ : ℝ) (f : ℂ → E) : E :=
  δ • f 0 + circleAverage (fun z => (poissonKernel 0 (c : ℂ) z - δ) • f z) 0 1

private theorem sep {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) {z : ℂ} (hz : ‖z‖ = 1) : z - (c:ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hz
  linarith

/-- The proposed density on the unit circle is everywhere nonnegative. -/
theorem density_nonneg {c δ : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hδ : 0 ≤ δ)
    (hscale : δ * (1 + c) ≤ 1 - c) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ poissonKernel 0 (c : ℂ) z - δ := by
  have hsep := norm_pos_iff.mpr (sep hc hc1 hz)
  have hdist : ‖z - (c:ℂ)‖ ≤ 1 + c := by
    simpa [hz, abs_of_nonneg hc] using norm_sub_le z (c:ℂ)
  simp only [poissonKernel_def, sub_zero, hz, one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  apply sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hsep)).mpr _)
  calc δ * ‖z - (c:ℂ)‖^2 ≤ δ * (1+c)^2 := by gcongr
       _ ≤ 1-c^2 := by nlinarith [mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ 1+c)]

theorem kernel_continuous {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    ContinuousOn (poissonKernel 0 (c:ℂ)) (sphere 0 1) := by
  change ContinuousOn (fun z => poissonKernel 0 (c:ℂ) z) _
  simp_rw [poissonKernel_def]
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  simp only [sub_zero]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sep hc hc1 (by simpa [mem_sphere] using hz)))

/-- Every entire test function sees the mask exactly as evaluation at `c`. -/
theorem average_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (δ : ℝ) (f : ℂ → E) (hf : Differentiable ℂ f) :
    average c δ f = f (c:ℂ) := by
  have hcball : (c:ℂ) ∈ ball (0:ℂ) 1 := by simpa [mem_ball, dist_zero_right, abs_of_nonneg hc] using hc1
  have cont := kernel_continuous hc hc1
  have hP := hf.diffContOnCl.circleAverage_poissonKernel_smul hcball
  have hmean : circleAverage f 0 1 = f 0 := hf.diffContOnCl.circleAverage
  unfold average
  simp_rw [sub_smul]
  have hi : CircleIntegrable (fun z => poissonKernel 0 (c:ℂ) z • f z) 0 1 :=
    (cont.smul hf.continuous.continuousOn).circleIntegrable zero_le_one
  have hj : CircleIntegrable (fun z => δ • f z) 0 1 :=
    (hf.continuous.const_smul δ).continuousOn.circleIntegrable zero_le_one
  rw [circleAverage_fun_sub hi hj, circleAverage_fun_smul, hmean]
  change _ + (circleAverage (poissonKernel 0 (c:ℂ) • f) 0 1 - _) = _
  rw [hP]; abel

/-- The parameters used in the draft give a probability density and lose at
most a factor two in amplitude over a whole block of `b` slots. -/
theorem parameters (b : ℕ) (hb : 0 < b) :
    let δ : ℝ := 1 / (4*b)
    let c := (1-δ)/(1+δ)
    0 ≤ c ∧ c < 1 ∧ δ * (1+c) = 1-c ∧ (1/2 : ℝ) ≤ c^b := by
  let δ : ℝ := 1 / (4*b)
  let c := (1-δ)/(1+δ)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : δ ≤ 1/4 := by dsimp [δ]; gcongr; linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : δ*(1+c) = 1-c := by dsimp [c]; field_simp; ring
  refine ⟨hc, hc1, he, ?_⟩
  have hbern := one_add_mul_le_pow (a := c-1) (by linarith) b
  rw [add_sub_cancel] at hbern
  have hc' : 1-2*δ ≤ c := by nlinarith [mul_le_mul_of_nonneg_left hc1.le hδ.le]
  have hbδ : (b:ℝ)*δ = 1/4 := by dsimp [δ]; field_simp
  nlinarith only [hbern, hbδ, mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg b)]

/-- Normalization and all positive moments at once, including the constant test `m=0`. -/
theorem moment {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (δ : ℝ) (m : ℕ) :
    average c δ (fun z => z^m) = (c : ℂ)^m :=
  average_analytic hc hc1 δ _ (differentiable_id.pow m)

end
end Collision.PhaseMask
