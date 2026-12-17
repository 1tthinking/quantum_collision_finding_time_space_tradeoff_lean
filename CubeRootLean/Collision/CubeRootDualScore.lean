module

public import Collision.CubeRootLocalPinch
import Mathlib.Tactic

/-! # Dual estimates from the resolvent score

The term weighted by s in the completed square controls the adjoint
of the fit on the input columns. Comparing to the pinched fit charges
only the loss of relative entropy. Comparing to the scalar multiple
of the identity charges the full relative entropy, including the
trace correction when the traces differ.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix MeasureTheory Filter
open scoped ComplexOrder BigOperators Topology
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (g : I → J) {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef) {s : ℝ}

/-- The adjoint term in the completed square. -/
theorem dual_score_le (hs : 0 < s) (Z : Matrix I I ℂ) :
    s * err Q (fit hq hp s - Z)ᴴ ≤ (fit hq hp s * P).trace.re - score Q P s Z := by
  rw [score_gap hq hp (show action Q P s _ = P from equation hq hp hs)]
  exact le_add_of_nonneg_right (err_nonneg hp _)

/-- Pinching changes the adjoint by at most the pointwise integrand of
the loss of relative entropy. -/
theorem dual_pinch_error (hs : 0 < s) :
    err Q (fit hq hp s - blockFit g hq hp s)ᴴ ≤ gap g hq hp s := by
  refine le_of_mul_le_mul_left ?_ hs
  apply (dual_score_le hq hp hs (blockFit g hq hp s)).trans_eq
  rw [block_score g hq hp hs, gap, integrand, integrand, pinch_trace, ← sub_div,
    mul_div_cancel₀ _ hs.ne']
  ring

/-- The resolvent integrand with the trace correction distributed along
the positive ray. -/
def baselineGap (s : ℝ) :=
  integrand hq hp s + (Q.trace.re - P.trace.re) / (1 + s)^2

/-- Comparison with the fit of two identical states. -/
theorem dual_energy_error (hs : 0 < s) :
    err Q (fit hq hp s - ((1:ℝ) / (1+s)) • (1 : Matrix I I ℂ))ᴴ ≤
      baselineGap hq hp s := by
  refine le_of_mul_le_mul_left ?_ hs
  apply (dual_score_le hq hp hs _).trans_eq
  rw [score, pair_energy, baselineGap, integrand]
  simp only [pairing, hp.isHermitian.eq, err, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    trace_smul, Complex.smul_re, smul_eq_mul]
  field_simp
  ring

/-- The trace correction is integrated against a probability density. -/
theorem baseline_density :
    IntegrableOn (fun s : ℝ => 1 / (1 + s)^2) (Set.Ioi 0) ∧
      (∫ s : ℝ in Set.Ioi 0, 1 / (1 + s)^2) = 1 := by
  let f := fun s : ℝ => -1 / (1 + s)
  have hc : ContinuousWithinAt f (Set.Ici 0) 0 :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show (1:ℝ) + 0 ≠ 0 by norm_num)).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Set.Ioi (0:ℝ)) : HasDerivAt f (1 / (1+s)^2) s := by
    change 0 < s at hs
    have h := (hasDerivAt_const s (-1:ℝ)).div ((hasDerivAt_id' s).const_add 1)
      (show 1 + s ≠ 0 by positivity)
    exact h.congr_deriv (by simp)
  have ht : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun _ _ => by positivity) ht
  refine ⟨hi, (integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht).trans ?_⟩
  simp [f]

/-- The full baseline energy integrates to the corrected relative entropy,
without any equality assumption on the traces. -/
theorem baseline_integral (hsup : supported hq hp) :
    IntegrableOn (baselineGap hq hp) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi 0, baselineGap hq hp s) = relative hq hp := by
  have h := integrand_integrable hq hp hsup
  have hc := baseline_density.1.const_mul (Q.trace.re - P.trace.re)
  have he : baselineGap hq hp = fun s =>
      integrand hq hp s + (Q.trace.re - P.trace.re) * (1 / (1+s)^2) := by
    funext s
    rw [baselineGap, ← mul_div_assoc, mul_one]
  rw [he]
  refine ⟨h.add hc, ?_⟩
  rw [integral_add h hc, integral_const_mul, baseline_density.2, relative_integral _ _ hsup]
  ring

end
end Collision.CubeRoot.LocalFit
