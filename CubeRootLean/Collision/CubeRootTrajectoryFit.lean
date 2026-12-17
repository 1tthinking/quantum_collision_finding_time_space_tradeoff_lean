module

public import Collision.CubeRootTrajectorySector
public import Collision.CubeRootMixtureFit
public import Collision.CubeRootSampleCount
import Mathlib.Tactic

/-! # Fitting the records of a phase-tagged trajectory

Partial recording takes linear combinations of trajectory columns.
Their span therefore obeys the original trajectory rank bound. The
diagonal masses, in contrast, use the mixture over stopped prefixes.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real Circuit PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

variable {N d k t b T S : ℕ} {ε m ρ : ℝ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

theorem trajectoryPrefix_rank (hd : d ≤ 2^S) (F : Fin N → Bool) :
    (trajectoryPrefix L D init P F).rank ≤ 2^S * (N^2 + 1)^b := by
  let v (j : Table N × History (Fin k) t) := L.run init j.1 j.2
  have h := D.trajectory_span v Prod.fst (phaseRows D P)
  simp only [Fintype.card_fin] at h
  rw [Matrix.rank_eq_finrank_span_cols, sq]
  refine le_trans ?_ (h.trans (Nat.mul_le_mul_right _ hd))
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨z,u⟩,rfl⟩
  have he : (trajectoryPrefix L D init P F).col (z,u) =
      (↑(√(1 / (Fintype.card (Table N) : ℝ))) : ℂ) •
      ∑ G, recordCoeffs (mask (F,F)).toList z G •
        (fun a => trajectoryColumns L D init P G a u) := by
    funext r
    rw [Matrix.col, Matrix.transpose_apply, trajectoryPrefix_apply, Pi.smul_apply, Complex.real_smul,smul_eq_mul]
  rw [he]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun G _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨(G,u), rfl⟩

variable [NeZero N] (k₀ : Fin k) (hi : ∑ j, mass (init j) ≤ 1)

include k₀ hi

theorem trajectory_fit_budget (hd : d ≤ 2^S) (ht : t+b ≤ T)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (mixtureFitError (trajectoryPrefix L D init P) ρ (ε⁻¹^2) m) ≤
      8 * ((S * log 2 + b * log ((N:ℝ)^2 + 1)) / ε) + 8192 * log (2*N) * (ε*m) := by
  have hr1 : ρ ≤ 1 := hr'.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le he' 3) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have bad := sampleBadMass_stop (trajectoryPrefix L D init P) L D k₀
    (ht.trans (Nat.le_succ T)) (trajectoryPrefix_mass L D init P k₀)
    rfl hi he he' hscale hm hr hr'
  rw [Fintype.card_fin] at bad
  apply (mixture_fit_bound _ (by positivity : 0 < 2^S * (N^2 + 1)^b)
    (trajectoryPrefix_rank L D init P hd) (trajectoryPrefix_trace_le L D init P k₀ hi)
    he (by linarith) hr hr1 (by positivity) (by rw [hm]; positivity)).trans
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  linarith only [bad]

theorem trajectory_sampled_budget (ht : t+b ≤ T)
    (he : 0 < ε) (hm : m = ε^3*T) (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (mixtureSampledMass (trajectoryPrefix L D init P) ρ) ≤ 2*(ε*m) :=
  sampleCount_budget _ L D k₀ ht (trajectoryPrefix_mass L D init P k₀) hi he hm hr hr'

/-- The fitted and sampled contributions at the algorithm's scale. -/
theorem trajectory_record_budget (hd : d ≤ 2^S) (ht : t+b ≤ T) (hb : 1 ≤ b)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : ε^9*T = (S:ℝ) + b) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (fun U => mixtureFitError (trajectoryPrefix L D init P) ρ (ε⁻¹^2) m U +
      mixtureSampledMass (trajectoryPrefix L D init P) ρ U) ≤
      8212 * log (2*N) * (ε*m) := by
  have h1 : 1 ≤ ε^9*T := hscale.symm ▸ le_add_of_nonneg_of_le (by positivity)
    (by exact_mod_cast hb)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
  have hl : 1/2 ≤ log (2*N) := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    exact (show 1/2 ≤ log 2 by linarith).trans (log_le_log (by norm_num) (by linarith))
  have hl' : 0 ≤ log (2*N) := by linarith
  have h2 : log 2 ≤ 2*log (2*N) :=
    (log_le_log (by norm_num) (show (2:ℝ) ≤ 2*N by linarith)).trans (by linarith)
  have hN : log ((N:ℝ)^2 + 1) ≤ 2 * log (2*N) := by
    have h := log_le_log (by positivity : 0 < (N:ℝ)^2 + 1)
      (show (N:ℝ)^2 + 1 ≤ (2*N)^2 by nlinarith)
    rw [log_pow] at h
    exact_mod_cast h
  have hinfo : (S * log 2 + b * log ((N:ℝ)^2 + 1)) / ε ≤
      2 * log (2*N) * (ε*m) := by
    rw [div_le_iff₀ he]
    apply (add_le_add (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S))
      (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg b))).trans
    rw [← add_mul, ← hscale, hm]
    have hw : ε^9 ≤ ε^5 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg T))
      (by positivity : 0 ≤ 2 * log (2*N))).trans_eq (by ring)
  have h₀ : 0 ≤ ε*m := by rw [hm]; positivity
  rw [sampleCost_add]
  apply (add_le_add (trajectory_fit_budget L D init P k₀ hi hd ht he he' h1 hm hr hr')
    (trajectory_sampled_budget L D init P k₀ hi ht he hm hr hr')).trans
  linarith only [hinfo,mul_le_mul_of_nonneg_right hl h₀]

end
end Collision.CubeRoot.Records
