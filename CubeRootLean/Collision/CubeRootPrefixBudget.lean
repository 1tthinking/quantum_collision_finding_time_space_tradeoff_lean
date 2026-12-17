module

public import Collision.CubeRootPrefixReveal
import Mathlib.Tactic

/-! # Sample-averaged fit error for an executed prefix

Averaging over the sample bias costs at most log work dimension divided
by the sample density in information. The counting estimate applies
at every bias. This yields the early fit bound for concrete prefixes,
including the cost of clipping.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression LocalFit Sampling MeasureTheory
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] {t T : ℕ} {ρ ε m : ℝ}
  (P : Circuit X Y Q B t) (init : B → Q → ℂ)

theorem sampleCost_sum {J : Type} [Fintype J] (w : J → ℝ) (f : J → (X → Bool) → ℝ) :
    sampleCost ε (fun b => ∑ j, w j * f j b) = ∑ j, w j * sampleCost ε (f j) := by
  have he : mean (fun b => ∑ j, w j * f j b) =
      fun θ => ∑ j, w j * mean (f j) θ := by
    funext θ
    simp only [mean, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  have hi (j : J) (_ : j ∈ univ) : IntervalIntegrable (fun θ => w j * mean (f j) θ)
      volume 0 ε := (continuous_const.mul (continuous_mean _)).intervalIntegrable _ _
  simp only [sampleCost, he, intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_const_mul, sum_div, mul_div_assoc]

omit [DecidableEq Y] in
theorem sampleCost_blocks (ρ : ℝ) (f : (X → Bool) → Database X Y → (X → Bool) → ℝ) :
    sampleCost ε (fun b => mean (fun F => ∑ d, f F d b) ρ) =
      mean (fun F => ∑ d, sampleCost ε (f F d)) ρ := by
  simpa only [Fintype.sum_prod_type, mean, mul_sum] using
    sampleCost_sum (ε := ε) (fun j : (X → Bool) × Database X Y => weight ρ j.1)
      (fun j => f j.1 j.2)

theorem sampleCost_add (f g : (X → Bool) → ℝ) :
    sampleCost ε (fun b => f b + g b) = sampleCost ε f + sampleCost ε g := by
  have he : mean (fun b => f b + g b) = fun t => mean f t + mean g t := by
    funext t
    simp only [mean, mul_add, sum_add_distrib]
  rw [sampleCost, he, intervalIntegral.integral_add
    ((continuous_mean _).intervalIntegrable _ _) ((continuous_mean _).intervalIntegrable _ _),
    add_div]
  rfl

omit [DecidableEq Y] in
theorem fixedPrefix_trace (F : X → Bool) :
    (gram (fixedPrefix P init F)).trace.re = ∑ D, massAt P init (mask (F,F)) D := by
  rw [gram, ← hs_trace, hs]
  simp only [mass, Fintype.sum_prod_type, fixedPrefix, Matrix.of_apply,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt (by positivity :
      0 ≤ 1 / (Fintype.card (X → Y) : ℝ)), massAt, PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, div_eq_inv_mul, mul_one]

variable [Nonempty Y]

omit [DecidableEq Y] in
theorem fixedPrefix_trace_le (hi : ∑ b, mass (init b) ≤ 1) (F : X → Bool) :
    (gram (fixedPrefix P init F)).trace.re ≤ 1 := by
  rw [fixedPrefix_trace]
  exact massAt_sum P init hi _

omit [Nonempty Y] in
theorem fixedBlock_partition (F : X → Bool) :
    ∑ d, gram (fixedBlock P init F d) = gram (fixedPrefix P init F) :=
  restrictColumns_gram _ _

variable [DecidableEq Q] [Nonempty Q]

theorem fixedBlock_entropy_le (hi : ∑ b, mass (init b) ≤ 1) (F : X → Bool) :
    ∑ d, workPotential (gram (fixedBlock P init F d)) ≤ log (Fintype.card Q) := by
  apply (sum_le_sum fun d _ => workPotential_le_log (gram_pos (fixedBlock P init F d))).trans
  rw [← sum_mul, ← Complex.re_sum, ← Matrix.trace_sum, fixedBlock_partition]
  have hQ : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos
  exact mul_le_of_le_one_left (log_nonneg hQ) (fixedPrefix_trace_le P init hi F)

theorem sampleInformation_le (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    sampleCost ε (sampleInformation P init ρ) ≤ log (Fintype.card Q) / ε := by
  have h (F : X → Bool) :
      ∑ d, sampleCost ε (prefixReveal P init F d).information ≤ log (Fintype.card Q) / ε := by
    apply (sum_le_sum fun d _ => (prefixReveal P init F d).information_budget he he').trans
    simp only [prefixReveal, revealColumns_start _ _ _ (workPotential_zero Q), ← sum_div]
    exact div_le_div_of_nonneg_right (fixedBlock_entropy_le P init hi F) he.le
  unfold sampleInformation
  rw [sampleCost_blocks ρ (fun F d => (prefixReveal P init F d).information), mean]
  apply (sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (h F) (weight_nonneg hr hr' F)).trans_eq
  rw [← sum_mul, weight_sum, one_mul]

theorem prefixInformation_averaged (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    (∫ θ in (0:ℝ)..ε, prefixInformation P init ρ θ) / ε ≤ log (Fintype.card Q) / ε := by
  apply le_trans _ (sampleInformation_le P init hi he he' hr hr')
  apply le_of_eq
  unfold sampleCost
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le he.le] at hθ
  exact prefixInformation_eq P init hr hr' hθ.1 (hθ.2.trans he')

omit [Nonempty Q] [DecidableEq Q] in
theorem sampleBadMass_le (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (sampleBadMass P init ρ (ε⁻¹^2) m) ≤
      1024 * log (2 * Fintype.card Y) * (ε*m) := by
  have hr1 : ρ ≤ 1 := hr'.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le he' 3) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  let K := 1024 * log (2 * Fintype.card Y) * (ε*m)
  have h (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) ε) :
      mean (sampleBadMass P init ρ (ε⁻¹^2) m) θ ≤ K := by
    rw [← prefixBadMass_eq P init hr hr1 hθ.1 (hθ.2.trans (by linarith))]
    exact prefix_bad_mass P init hr hθ.1 hcard hi ht he he' hscale hm hr' hθ.2
  rw [sampleCost, div_le_iff₀ he]
  apply (intervalIntegral.integral_mono_on he.le ((continuous_mean _).intervalIntegrable _ _)
    (continuous_const (y := K) |>.intervalIntegrable _ _) h).trans_eq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

omit [Nonempty Q] in
theorem sampleFitError_le {c : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    sampleCost ε (sampleFitError P init ρ c m) ≤
      8 * (sampleCost ε (sampleInformation P init ρ) + sampleCost ε (sampleBadMass P init ρ c m)) := by
  rw [← sampleCost_add]
  apply sampleCost_mono he he'
  intro b
  simp only [sampleInformation, sampleBadMass, sampleFitError, mean, ← sum_add_distrib,
    ← mul_add, mul_sum]
  refine sum_le_sum fun F _ => sum_le_sum fun d _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hr hr' F)
  let R := prefixReveal P init F d
  rw [mul_add]
  exact (record_fit_scaled (R.X b) (R.Y b) (R.prob b) hc hm (R.total b)
    (R.prob_nonneg b) (R.prob_trace b)).2

/-- The averaged squared fit error for a prefix of at most T+1 queries.
The right hand side depends on work dimension and the clipping parameters. -/
theorem prefix_fit_budget (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (sampleFitError P init ρ (ε⁻¹^2) m) ≤
      8 * (log (Fintype.card Q) / ε) + 8192 * log (2 * Fintype.card Y) * (ε*m) := by
  have hr1 : ρ ≤ 1 := hr'.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le he' 3) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have he1 : ε ≤ 1 := by linarith
  have hm' : 0 ≤ m := by rw [hm]; positivity
  apply (sampleFitError_le P init (by positivity) hm' he he1 hr hr1).trans
  have hi' := sampleInformation_le P init hi he he1 hr hr1
  have hb := sampleBadMass_le P init hcard hi ht he he' hscale hm hr hr'
  exact (mul_le_mul_of_nonneg_left (add_le_add hi' hb)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

end
end Collision.CubeRoot.Records
