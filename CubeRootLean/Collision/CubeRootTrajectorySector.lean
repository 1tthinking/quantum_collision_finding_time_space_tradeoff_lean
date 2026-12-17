module

public import Collision.CubeRootTrajectoryPrefix
public import Collision.CubeRootPrefixSector
import all Collision.CubeRootPrefixSector
import Mathlib.Tactic

/-! # Hidden sectors of the compressed trajectory

The sector identifies the address, time and frequency. The two signs
share one sector. Partial recording preserves the mass of each work
row, so summing over the visible assignments charges a row only when
its address is hidden.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Circuit PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix
noncomputable section

variable {N d k t b : ℕ} {ρ : ℝ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

def workGroup (r : WorkRow d k b) : Option (Fin N × Fin b × Fin (2*N)) :=
  (workSector D P r).map (fun (j,u,f,_) => (j,u,f))

namespace Records

/-- One visible assignment in the recorded trajectory ensemble. -/
def trajectoryBlock (F : Fin N → Bool) (z : Database (Fin N) (Fin N)) :=
  restrictColumns (trajectoryPrefix L D init P F) (fun j => outside (F,F) j.1) z

theorem trajectoryBlock_partition (F : Fin N → Bool) :
    ∑ z, gram (trajectoryBlock L D init P F z) = gram (trajectoryPrefix L D init P F) :=
  restrictColumns_gram _ _

variable [NeZero N] (k₀ : Fin k) (hi : ∑ j, mass (init j) ≤ 1)

include k₀ hi in
theorem trajectoryPrefix_trace_le (F : Fin N → Bool) :
    (gram (trajectoryPrefix L D init P F)).trace.re ≤ 1 := by
  rw [gram, ← hs_trace, hs]
  simp only [mass]
  rw [sum_comm, Fintype.sum_prod_type]
  simp_rw [trajectoryPrefix_mass L D init P k₀, stopMean_sum]
  exact L.stopMean_le D k₀ _ zero_le_one fun _ _ L' => massAt_sum L' init hi _

theorem trajectoryPrefix_diag (F G : Fin N → Bool) (q : WorkRow d k b) :
    (gram (trajectoryPrefix L D init P F) q q).re =
      (gram (trajectoryPrefix L D init P G) q q).re := by
  let A : HiddenDatabase.Wave (WorkRow d k b) →ₗ[ℝ] ℂ :=
    { toFun := fun v => v q, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let v (h : History (Fin k) t) (H : Table N) : HiddenDatabase.Wave (WorkRow d k b) :=
    WithLp.toLp 2 (fun r => trajectoryColumns L D init P H r h)
  have hm (xs : List (Fin N)) (h : History (Fin k) t) :
      ∑ z, ‖encode xs (v h) z q‖^2 = ∑ H, ‖v h H q‖^2 := by
    have h' := oracle_marginal xs (fun H => A (v h H))
    change ∑ z, ‖encode xs (fun H => A (v h H)) z‖^2 = _ at h'
    simp only [encode_map] at h'
    exact h'
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Fintype.sum_prod_type,
    trajectoryPrefix, Matrix.of_apply, norm_smul, mul_pow, ← mul_sum]
  rw [sum_comm, sum_comm (t := (univ : Finset (History (Fin k) t)))]
  simp only [v] at hm
  simp only [hm]

private theorem blockProb_sum_blocks {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype Z] (g : I → Option J) (M : Z → Matrix I I ℂ) :
    (∑ z, ∑ j, blockProb g (M z) (some j)) =
      ∑ j, blockProb g (∑ z, M z) (some j) := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold blockProb
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : g q = some j <;> simp [h, Matrix.sum_apply, Complex.re_sum]

include k₀ hi

theorem trajectoryPrefix_hidden (hr : 0 ≤ ρ) :
    mean (fun F => ∑ j, blockProb (hiddenSector (workGroup D P) F)
      (gram (trajectoryPrefix L D init P F)) (some j)) ρ ≤ ρ := by
  let M := gram (trajectoryPrefix L D init P (fun _ => false))
  let a := workGroup D P
  have h (F : Fin N → Bool) (j : Fin N × Fin b × Fin (2*N)) :
      blockProb (workGroup D P) (gram (trajectoryPrefix L D init P F)) (some j) =
        blockProb a M (some j) := by
    unfold blockProb a
    refine sum_congr rfl fun q _ => ?_
    split
    · exact trajectoryPrefix_diag L D init P F _ q
    · rfl
  have hu : (∑ j, blockProb a M (some j)) ≤ 1 := by
    have he := (blockProb_sum a M).trans_le (trajectoryPrefix_trace_le L D init P k₀ hi _)
    rw [Fintype.sum_option] at he
    exact (le_add_of_nonneg_left (blockProb_nonneg a (gram_pos _) none)).trans he
  simp only [mean, mul_sum, hiddenSector_prob, h]
  rw [sum_comm]
  apply le_trans _ (mul_le_of_le_one_right hr hu)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply Eq.le
  calc
    _ = ∑ F : Fin N → Bool, (if F j.1 then weight ρ F else 0) * blockProb a M (some j) :=
      sum_congr rfl fun F _ => by cases hf : F j.1 <;> simp
    _ = _ := by rw [← sum_mul, Sampling.weight_bit]

/-- After revealing all visible cells, the average total mass of hidden
query sectors is at most the probability of hiding one address. -/
theorem trajectoryBlock_hidden (hr : 0 ≤ ρ) :
    mean (fun F => ∑ z, ∑ j, blockProb (hiddenSector (workGroup D P) F)
      (gram (trajectoryBlock L D init P F z)) (some j)) ρ ≤ ρ := by
  simp only [blockProb_sum_blocks, trajectoryBlock_partition]
  exact trajectoryPrefix_hidden L D init P k₀ hi hr

theorem trajectoryPrefix_price {a : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ha : 1 ≤ a) :
    mean (fun F => sectorPrice a (hiddenSector (workGroup D P) F)
      (gram (trajectoryPrefix L D init P F))) ρ ≤
      (Fintype.card (Fin N × Fin b × Fin (2*N)) : ℝ) * a⁻¹ + log a * ρ := by
  have h := trajectoryPrefix_hidden L D init P k₀ hi hr
  have htr : ∑ F, weight ρ F * (gram (trajectoryPrefix L D init P F)).trace.re ≤ 1 := by
    apply (sum_le_sum fun F _ => mul_le_of_le_one_right (weight_nonneg hr hr' F)
      (trajectoryPrefix_trace_le L D init P k₀ hi F)).trans_eq
    exact weight_sum _
  simp only [mean, sectorPrice, mul_add, sum_add_distrib]
  simp_rw [mul_left_comm (weight ρ _) _ _, ← mul_sum]
  exact add_le_add (mul_le_of_le_one_right (by positivity) htr)
    (mul_le_mul_of_nonneg_left h (log_nonneg ha))

/-- The sector entropy price averaged over masks and summed over all
visible assignments is proportional to the hiding probability. -/
theorem trajectoryBlock_price (hb : b ≤ N) (hr : 1/(N:ℝ) ≤ ρ) (hr' : ρ ≤ 1) :
    mean (fun F => ∑ z, sectorPrice ((2*(N:ℝ))^4) (hiddenSector (workGroup D P) F)
      (gram (trajectoryBlock L D init P F z))) ρ ≤ 6 * ρ * log (2 * N) := by
  have hN : 1 ≤ N := NeZero.pos N
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 1 ≤ (2 * (N:ℝ))^4 := one_le_pow₀ (by linarith)
  have hJ : Fintype.card (Fin N × Fin b × Fin (2*N)) ≤ 4*N^3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ N * (N * (2*N)) := by gcongr
      _ = 2*N^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hr0 : 0 ≤ ρ := (by positivity : (0:ℝ) ≤ 1/N).trans hr
  simp only [sectorPrice_sum, trajectoryBlock_partition]
  exact (trajectoryPrefix_price L D init P k₀ hi hr0 hr' ha).trans (price_bound hN hJ hr)

end Records
end
end Collision.CubeRoot
