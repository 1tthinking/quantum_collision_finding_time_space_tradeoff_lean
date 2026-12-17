module

public import Collision.CubeRootMixtureReveal
public import Collision.CubeRootSector
import all Collision.CubeRootRecordCount
import Mathlib.Tactic

/-! # Expected number of records dropped by sampling

Only a fraction of the hidden records are sampled. Compressing all
remaining cells first lets us use the support bound independently of
both masks.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B I J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    [Fintype Q] [Fintype B] [Fintype I] [Fintype J] {t n T : ℕ} {m ε ρ θ : ℝ}

theorem mean_recordCount (S : Finset X) (q : ℝ) :
    mean (fun D => (recordCount S D : ℝ)) q = S.card * q := by
  have h (D : X → Bool) :
      (recordCount S D : ℝ) = ∑ i ∈ S, if D i then (1:ℝ) else 0 := by
    simp [recordCount]
  simp only [mean,h,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp [weight_bit]

theorem prefix_sampled_count (L : Circuit X Y Q B n) (init : B → Q → ℂ)
    (hi : ∑ j, mass (init j) ≤ 1) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    ∑ z, drawWeight L init ρ θ z * nSample z ≤ n * (ρ*θ) := by
  have hu (c : Coins X) (i : X) (hi : i ∉ mask c) (E : Database X Y) (a : Option Y) :
      nSample (c, Function.update E i a) = nSample (c,E) := by
    have hif : c.2 i = false := by simpa [mask] using hi
    have hthin : thin c.2 c.1 i = false := by simp [thin,hif]
    simp only [nSample, count_update _ _ hthin]
  have he (E : Database X Y) :
      mean (fun U => mean (fun F => nSample ((U,F),E)) ρ) θ = (active E).card * (ρ*θ) :=
    (mean_thin (fun F => (recordCount (active E) F : ℝ)) ρ θ).trans (mean_recordCount _ _)
  rw [draw_sum L init ρ θ nSample hu]
  simp only [he]
  apply le_trans (b := ∑ E, massAt L init univ E * (n * (ρ*θ)))
  · refine sum_le_sum fun E _ => ?_
    by_cases hs : (active E).card ≤ n
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
        (massAt_nonneg L init _ _)
    · have hz (h : History B n) := prefix_support L init h E (lt_of_not_ge hs)
      simp [massAt,hz]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (massAt_sum L init hi _)

variable (A : (X → Bool) → Matrix I (Database X Y × J) ℂ)

/-- Charge one unit for each sampled nonblank record, with its actual
probability in the recorded trajectory. -/
def mixtureSampledMass (ρ : ℝ) (U : X → Bool) : ℝ :=
  mean (fun F => ∑ E : Database X Y,
    (∑ j, ∑ r, ‖A F r (E,j)‖^2) * nSample ((U,F),E)) ρ

omit [Nonempty Y] in
theorem mixtureSampledMass_eq (ρ θ : ℝ) :
    mean (mixtureSampledMass A ρ) θ = ∑ z, mixtureWeight A ρ θ z * nSample z := by
  simp only [mixtureSampledMass, mean, Fintype.sum_prod_type, mixtureWeight, coinWeight,
    mul_sum,sum_mul,mul_assoc]

variable [DecidableEq B] (L : Circuit X Y Q B t) (D : Circuit X Y Q B n) (k₀ : B)
    {init : B → Q → ℂ}

theorem sampleCount_stop (ht : t+n ≤ T)
    (hA : ∀ F E, (∑ j, ∑ i, ‖A F i (E,j)‖^2) =
      L.stopMean D k₀ (fun _ P => massAt P init (mask (F,F)) E))
    (hi : ∑ j, mass (init j) ≤ 1) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    mean (mixtureSampledMass A ρ) θ ≤ T * (ρ*θ) := by
  have he (z : Draw X Y) :
      mixtureWeight A ρ θ z * nSample z =
        L.stopMean D k₀ (fun _ P => drawWeight P init ρ θ z * nSample z) := by
    rw [mixtureWeight, hA, Circuit.stopMean_mul, mul_comm, Circuit.stopMean_mul]
    congr 1
    funext k P
    rw [mul_comm]
    rfl
  rw [mixtureSampledMass_eq]
  simp only [he, Circuit.stopMean_sum]
  exact L.stopMean_le D k₀ _ (by positivity) fun k hk P =>
    (prefix_sampled_count P init hi hρ hθ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.trans ht) (by positivity))

theorem sampleCount_budget (ht : t+n ≤ T)
    (hA : ∀ F E, (∑ j, ∑ i, ‖A F i (E,j)‖^2) =
      L.stopMean D k₀ (fun _ P => massAt P init (mask (F,F)) E))
    (hi : ∑ j, mass (init j) ≤ 1) (he : 0 < ε) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (mixtureSampledMass A ρ) ≤ 2*(ε*m) := by
  have h (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) ε) : mean (mixtureSampledMass A ρ) θ ≤ 2*(ε*m) := by
    apply (sampleCount_stop A L D k₀ ht hA hi hr hθ.1).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hr' hθ.2 hθ.1 (by positivity)) (Nat.cast_nonneg T)).trans_eq
    rw [hm]
    ring
  rw [sampleCost, div_le_iff₀ he]
  apply (intervalIntegral.integral_mono_on he.le ((continuous_mean _).intervalIntegrable _ _)
    (continuous_const (y := 2*(ε*m)) |>.intervalIntegrable _ _) h).trans_eq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

end
end Collision.CubeRoot.Records
