module

public import Collision.CubeRootPoolBudget
public import Collision.CubeRootTrajectoryFit
import Mathlib.Tactic

/-! # The sampled-sign budget on the actual interval

The first change isolates the queried sector. When its address was
sampled, the second change forgets its label. Both estimates use the
same mask and sample. Their total cost is proportional to the density
of hidden addresses.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real Circuit PartialCompression LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {ε ρ : ℝ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) (c m : ℝ)

/-- The sum of the refitting budget and the actual squared pool changes. -/
def signChange (F : Fin N → Bool) (z : Database (Fin N) (Fin N)) (U : Fin N → Bool) :=
  let X := trajectoryBlock L D init P F z
  let g := hiddenSector (workGroup D P) F
  let ζ := hiddenLabel (B := Fin k) (Y := Fin N) (t := t) F
  groupCost X ζ g Prod.fst c m U + 8 * (revealColumns X ζ).loss g U

abbrev signBudget (ρ : ℝ) (U : Fin N → Bool) :=
  mean (fun F => ∑ z, signChange L D init P c m F z U) ρ

variable [NeZero N]

theorem signChange_le (F : Fin N → Bool) (z : Database (Fin N) (Fin N))
    (he : 0 < ε) (he' : ε ≤ 1) :
    let X := trajectoryBlock L D init P F z
    let g := hiddenSector (workGroup D P) F
    sampleCost ε (signChange L D init P c m F z) ≤
      1030 * (log (2*N) / ε) * (∑ u, blockProb g (gram X) (some u)) +
      (1022 / ε) * sectorPrice ((2 * (N:ℝ))^4) g (gram X) := by
  intro X g
  let ζ := hiddenLabel (B := Fin k) (Y := Fin N) (t := t) F
  have hn0 : 0 < N := NeZero.pos _
  have ha : 0 < (2 * (N:ℝ))^4 := by positivity
  have h := sampled_groups X ζ g Prod.fst c m he he' ha
  have h' := sampled_refit_loss X ζ g he he' ha
  change sampleCost ε (fun U => groupCost X ζ g Prod.fst c m U +
    8 * (revealColumns X ζ).loss g U) ≤ _
  rw [sampleCost_add, sampleCost_mul]
  apply (add_le_add h (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 8))).trans
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
  have hl : log (Fintype.card (Option (Fin N))) ≤ log (2*N) := by
    simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact log_le_log (by positivity) (by linarith)
  have hmass : 0 ≤ ∑ u, blockProb g (gram X) (some u) :=
    sum_nonneg fun _ _ => blockProb_nonneg _ (gram_pos _) _
  have hm := mul_le_mul_of_nonneg_left hl hmass
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr he.le)]

theorem trajectory_sign_budget (k₀ : Fin k) (hi : ∑ j, mass (init j) ≤ 1)
    (hb : b ≤ N) (he : 0 < ε) (he' : ε ≤ 1) (hr : 1/(N:ℝ) ≤ ρ) (hr' : ρ ≤ 1) :
    sampleCost ε (signBudget L D init P c m ρ) ≤ 7162 * ρ * log (2 * N) / ε := by
  have hr0 : 0 ≤ ρ := le_trans (by positivity) hr
  have hh := trajectoryBlock_hidden L D init P k₀ hi hr0
  have hp := trajectoryBlock_price L D init P k₀ hi hb hr hr'
  let α := 1030 * (log (2*N) / ε)
  let β := 1022 / ε
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
  have ha : 0 ≤ α :=
    mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by linarith)) he.le)
  have hb' : 0 ≤ β := by unfold β; positivity
  unfold signBudget
  rw [sampleCost_blocks]
  apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left hh ha)
    (mul_le_mul_of_nonneg_left hp hb')).trans_eq (by unfold α β; ring))
  simp only [mean, Finset.mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun F _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm α, mul_left_comm β, ← mul_add]
  exact mul_le_mul_of_nonneg_left (signChange_le L D init P c m F z he he')
    (weight_nonneg hr0 hr' F)

end
end Collision.CubeRoot.Records
