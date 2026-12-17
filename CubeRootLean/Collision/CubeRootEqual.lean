module

public import Collision.CubeRootCharge
import Mathlib.Tactic

/-! # Fitting at the trace-matching scale

Compare the matrix optimizer with the scalar optimizer tensored
with the identity. The latter produces Y exactly. Its integral
accounts for the scale correction in the relative entropy.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq K]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef)
  {u s : ℝ}

def scalarFit (I : Type) [DecidableEq I] (u s : ℝ) : Matrix I I ℂ :=
  (u^2/(s+u^2)) • (1 : Matrix I I ℂ)

def scalarGap (u s : ℝ) := integrand hq hp s -
  Q.trace.re * (((u^2)^2/(s*1+u^2)-u^2/(1+s))/s)

def scaledRelative (u : ℝ) := relative hq hp + P.trace.re - Q.trace.re - P.trace.re * log (u^2)

omit [Fintype I] in
theorem continuousOn_scalarFit (hu : 0 < u) :
    ContinuousOn (scalarFit I u) (Set.Ioi 0) :=
  (continuousOn_const.div (continuousOn_id.add continuousOn_const)
    (fun _ h => (add_pos h (pow_pos hu 2)).ne')).smul continuousOn_const

include hp in
theorem scalar_score (hu : 0 < u) (hs : 0 < s)
    (ht : P.trace.re = u^2 * Q.trace.re) :
    score Q P s (scalarFit I u s) = Q.trace.re * ((u^2)^2/(s*1+u^2)) := by
  rw [score, pair_energy]
  simp only [scalarFit, pairing, hp.isHermitian.eq, err, conjTranspose_smul, star_trivial,
    conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    trace_smul, Complex.smul_re, smul_eq_mul, ht, mul_one]
  field_simp
  ring

theorem scalar_error (hu : 0 < u) (ht : P.trace.re = u^2 * Q.trace.re)
    (s : ℝ) (hs : 0 < s) :
    err P (fit hq hp s - scalarFit I u s) ≤ s * scalarGap hq hp u s := by
  apply (score_le hq hp hs _).trans_eq
  rw [scalar_score (Q := Q) hp hu hs ht, scalarGap, integrand, ht, mul_sub s, mul_div_cancel₀ _ hs.ne',
    mul_left_comm s Q.trace.re, mul_div_cancel₀ _ hs.ne']
  ring

theorem scalar_gap_integral (hu : 0 < u) (ht : P.trace.re = u^2 * Q.trace.re)
    (hs : supported hq hp) : IntegrableOn (scalarGap hq hp u) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, scalarGap hq hp u s) = scaledRelative hq hp u := by
  have h := integrand_integrable hq hp hs
  have h' := (scalar_integrable (pow_pos hu 2) zero_lt_one).const_mul Q.trace.re
  refine ⟨h.sub h', ?_⟩
  unfold scalarGap scaledRelative
  rw [integral_sub h h', integral_const_mul, scalar_integral (pow_pos hu 2) zero_lt_one,
    relative_integral hq hp hs, log_one, ht]
  ring

variable (X : Matrix I J ℂ) (Y : Matrix I K ℂ)

theorem scalar_output (hu : 0 < u) :
    averageOutput Y (scalarFit I u) u = Y := by
  have hc : (∫ _a in (1:ℝ)..2, Y) = Y := by norm_num
  refine Eq.trans (intervalIntegral.integral_congr ?_) hc
  intro a ha
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ha
  have ha' := zero_lt_one.trans_le ha.1
  have hr : ((1+a)/a)*(1-u^2/(a*u^2+u^2)) = 1 := by field_simp; ring
  change produced Y (scalarFit I u) a u = Y
  rw [produced, scalarFit, Matrix.smul_mul, Matrix.one_mul]
  rw [← show (1-u^2/(a*u^2+u^2)) • Y = Y - (u^2/(a*u^2+u^2)) • Y from
    by rw [sub_smul, one_smul], smul_smul, hr, one_smul]

theorem average_equal (hu : 0 < u) (ht : (gram Y).trace.re = u^2 * (gram X).trace.re)
    (hs : supported (gram_pos X) (gram_pos Y)) :
    Collision.CubeRoot.hs (X * average X Y u - Y) ≤ 8 * scaledRelative (gram_pos X) (gram_pos Y) u := by
  obtain ⟨hi,hv⟩ := scalar_gap_integral _ _ hu ht hs
  have h := average_error X Y (scalarFit I u) hu (continuousOn_scalarFit hu)
    (scalar_error _ _ hu ht) hi
  rwa [scalar_output Y hu, hv] at h

end
end Collision.CubeRoot.LocalFit
