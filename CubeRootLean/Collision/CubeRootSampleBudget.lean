module

public import Collision.CubeRootRevealBudget
public import Collision.CubeRootRevealColumns
import Mathlib.Tactic

/-! # Record costs for a concrete matrix with a classical column observable

The same sample law bounds the failure of the clipped fit and the cost
of changing the fit on the query sectors. The first inequality separates
out the mass of clipped labels so that the counting bound can be used.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

open Sampling
variable {A V I J K B : Type} [Fintype A] [Fintype V] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype B] [DecidableEq B] {ε : ℝ}

/-- Uniform choice of sample density followed by independent coins. -/
def sampleCost (ε : ℝ) (f : (A → Bool) → ℝ) :=
  (∫ θ in (0:ℝ)..ε, mean f θ) / ε

theorem sampleCost_mono (he : 0 < ε) (he' : ε ≤ 1) (f g : (A → Bool) → ℝ)
    (h : ∀ b, f b ≤ 8 * g b) : sampleCost ε f ≤ 8 * sampleCost ε g := by
  unfold sampleCost
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on he.le
    ((continuous_mean f).intervalIntegrable _ _) ((continuous_const.mul
    (continuous_mean g)).intervalIntegrable _ _) ?_) he.le
  intro θ hθ
  rw [mean, mean, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h b) (weight_nonneg hθ.1 (hθ.2.trans he') b)

namespace Reveal
variable (R : Reveal A V I J K)

def bad (c m : ℝ) (b : A → Bool) :=
  ∑ z, recordBadMass (R.Y b z) (R.prob b z) c m

def fitError (c m : ℝ) (b : A → Bool) :=
  𝔼 y, ∑ i, hs (√(Fintype.card V : ℝ) • recordTarget (R.Y b) y i -
    sampleColumns (R.X b) * scaledRecordMap (R.X b) (R.Y b) (R.prob b) c m y i)

theorem fit_budget [Nonempty V] (he : 0 < ε) (he' : ε ≤ 1) {c m : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) :
    sampleCost ε (R.fitError c m) ≤
      8 * (R.potential workPotential (fun _ => false) / ε + sampleCost ε (R.bad c m)) := by
  have h (b) : R.fitError c m b ≤ 8 * (R.information b + R.bad c m b) := by
    rw [mul_add]
    exact (record_fit_scaled (R.X b) (R.Y b) (R.prob b) hc hm (R.total b)
      (R.prob_nonneg b) (R.prob_trace b)).2
  apply (sampleCost_mono he he' _ _ h).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have heq : sampleCost ε (fun b => R.information b + R.bad c m b) =
      sampleCost ε R.information + sampleCost ε (R.bad c m) := by
    have hh : mean (fun b => R.information b + R.bad c m b) = fun t =>
        mean R.information t + mean (R.bad c m) t := by
      funext t
      simp only [mean, mul_add, sum_add_distrib]
    rw [sampleCost, hh, intervalIntegral.integral_add
      ((continuous_mean _).intervalIntegrable _ _) ((continuous_mean _).intervalIntegrable _ _),
      add_div]
    rfl
  rw [heq]
  exact add_le_add (R.information_budget he he') le_rfl
end Reveal

variable (X : Matrix I J ℂ) (ζ : A → J → Option V)

theorem sampled_fit [Nonempty V] (he : 0 < ε) (he' : ε ≤ 1) {c m : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (ht : (gram X).trace.re ≤ 1) :
    let R := revealColumns X ζ
    sampleCost ε (R.fitError c m) ≤
      8 * (entropy (gram X) / ε + sampleCost ε (R.bad c m)) := by
  intro R
  apply (R.fit_budget he he' hc hm).trans
  have h := workPotential_le_entropy (gram_pos X) ht
  unfold R
  rw [revealColumns_start X ζ _ (workPotential_zero I)]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h he.le) le_rfl)
    (by norm_num)

variable (g : I → B)

omit [DecidableEq J] in
theorem sampled_loss (he : 0 < ε) (he' : ε ≤ 1) (ht : (gram X).trace.re ≤ 1) :
    sampleCost ε ((revealColumns X ζ).loss g) ≤
      (∑ j, negMulLog (blockProb g (gram X) j)) / ε := by
  refine (revealColumns X ζ).loss_budget g he he' fun b => ?_
  let M := fun z => gram ((revealColumns X ζ).X b z)
  have h : ∑ z, M z = gram X := revealColumns_partition X ζ b
  have ht' : (∑ z, M z).trace.re ≤ 1 := by rwa [h]
  have hh := entropy_pinch_upper_sum g M (fun z => gram_pos _) ht'
  rwa [h] at hh

/-- Whenever the physical column still determines the sign, this bound
applies to the very same clipped record maps as the fitting bound. -/
theorem sampled_tag [Nonempty V] {D : Type} [Fintype D] [DecidableEq D]
    (he : 0 < ε) (he' : ε ≤ 1) (ht : (gram X).trace.re ≤ 1)
    (c m : ℝ) (tag : A → I → D) (read : A → B → J → D)
    (hx : ∀ i, Correct g (tag i) (read i) X) :
    let R := revealColumns X ζ
    sampleCost ε (fun b => 𝔼 y, ∑ i, hs (wrong g (tag i) (fun j k => read i j k.1)
      (sampleColumns (R.X b) * scaledRecordMap (R.X b) (R.Y b) (R.prob b) c m y i))) ≤
      8 * ((∑ j, negMulLog (blockProb g (gram X) j)) / ε) := by
  intro R
  refine le_trans (sampleCost_mono he he' _ (R.loss g) ?_)
    (mul_le_mul_of_nonneg_left (sampled_loss X ζ g he he' ht) (by norm_num))
  intro b
  refine record_tag_scaled (R.X b) (R.Y b) (R.prob b) c m (R.total b)
    (g := g) (tag := tag) (readX := fun i _ => read i) (read := fun i _ => read i) ?_ ?_
  · intro i z a k h
    simp [R, revealColumns, restrictColumns, hx i a k h]
  · intro i z y a k h
    simp [R, revealColumns, restrictColumns, hx i a k h]


end
end Collision.CubeRoot.LocalFit
