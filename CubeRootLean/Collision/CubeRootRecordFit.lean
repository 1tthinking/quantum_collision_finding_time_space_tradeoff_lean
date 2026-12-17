module

public import Collision.CubeRootEnsembleFit
public import Collision.CubeRootClippedFit
import Mathlib.Tactic

/-! # Fit of a record conditional on a sample

Each block is indexed by the observed record string. Its column operators
are assembled diagonally, so the caps are uniform in the number of strings.
We keep the blank outcome in the entropy bound and only fit the nonblank
targets. Clipping adds a charge on the bad labels alone.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I J K A V Z : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype V] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {c m : ℝ}

/-- Subnormalized information of one record, including its blank outcome. -/
def recordInformation (X : Matrix I J ℂ) (Y : Option V → Matrix I K ℂ)
    (p : Option V → ℝ) : ℝ :=
  entropy (gram X) - (∑ y, entropy (gram (Y y))) - ∑ y, (gram (Y y)).trace.re * log (p y)

/-- Total target mass in the labels that are subject to clipping. -/
def recordBadMass (Y : A → Option V → Matrix I K ℂ) (p : A → Option V → ℝ)
    (c m : ℝ) : ℝ :=
  ∑ i, ∑ y ∈ badLabels c m (fun j v => p j (some v)) i, hs (Y i (some y))

omit [DecidableEq I] [DecidableEq K] in
private theorem hs_swap (U W : Matrix I K ℂ) : hs (U - W) = hs (W - U) := by
  simp only [hs, mass, Matrix.sub_apply, norm_sub_rev]

section OneBlock

variable (X : Matrix I J ℂ) (Y : A → Option V → Matrix I K ℂ) (p : A → Option V → ℝ)

/-- Fit on a fixed sample block, charging the blank only in the information. -/
theorem record_block_error (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hsum : ∀ i, ∑ y, gram (Y i y) = gram X) (hp : ∀ i y, 0 ≤ p i y)
    (ht : ∀ i y, (gram (Y i y)).trace.re = p i y * (gram X).trace.re) :
    (∑ i, ∑ y, hs (Y i (some y) - X * clipped X (fun j v => Y j (some v)) c m
      (fun j v => p j (some v)) y i)) ≤
      8 * (∑ i, recordInformation X (Y i) (p i)) + 8 * recordBadMass Y p c m := by
  have he (i : A) (y : V) : hs (Y i (some y)) = p i (some y) * hs X := by
    rw [hs_trace, hs_trace]
    exact ht i (some y)
  apply (sum_clipped_error X (fun i y => Y i (some y)) hc hm
    (fun i y => hp i (some y)) he).trans
  apply add_le_add_left
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (average_ensemble_of_probs X (Y i) (hsum i) (p i) (hp i) (ht i))
  rw [Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold hs mass; positivity))
  exact le_of_eq (sum_congr rfl fun _ _ => hs_swap _ _)

end OneBlock

section Assembly

variable [Fintype Z] [DecidableEq Z]
  (X : Z → Matrix I J ℂ) (Y : Z → A → Option V → Matrix I K ℂ)
  (p : Z → A → Option V → ℝ)

/-- Fixed-label record maps, diagonal over the observed sample. -/
def recordMap (c m : ℝ) (y : V) (i : A) : Matrix (J × Z) (K × Z) ℂ :=
  blockDiagonal fun z => clipped (X z) (fun j v => Y z j (some v)) c m
    (fun j v => p z j (some v)) y i

/-- The fitted target for a nonblank label. -/
def recordTarget (y : V) (i : A) : Matrix I (K × Z) ℂ :=
  sampleColumns fun z => Y z i (some y)

/-- Unscaled assembly of the clipped fits. All probabilities and traces
are conditional on the same sample string, including null blocks. -/
theorem record_fit (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hsum : ∀ z i, ∑ y, gram (Y z i y) = gram (X z)) (hp : ∀ z i y, 0 ≤ p z i y)
    (ht : ∀ z i y, (gram (Y z i y)).trace.re = p z i y * (gram (X z)).trace.re) :
    (∀ y, SingleCap (recordMap X Y p c m y) (3*c / Fintype.card V) ∧
      RightCap (recordMap X Y p c m y) (3*c*m / Fintype.card V)) ∧
    (∑ i, ∑ y, hs (recordTarget Y y i - sampleColumns X * recordMap X Y p c m y i)) ≤
      8 * (∑ z, ∑ i, recordInformation (X z) (Y z i) (p z i)) +
        8 * ∑ z, recordBadMass (Y z) (p z) c m := by
  constructor
  · intro y
    exact block_caps _ (fun z => clipped_caps (X z) (fun i v => Y z i (some v)) hc hm
      (fun i v => p z i (some v)) y)
  have he := sum_le_sum (s := univ) fun z _ =>
    record_block_error (X z) (Y z) (p z) hc hm (hsum z) (hp z) (ht z)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he
  apply le_trans _ he
  simp only [recordTarget, recordMap, hs_sampleColumns_sub]
  rw [sum_comm (s := (univ : Finset Z))]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

/-- Absorb the square root of the number of labels into the maps for
use with a uniformly random common label. -/
def scaledRecordMap (c m : ℝ) (y : V) (i : A) : Matrix (J × Z) (K × Z) ℂ :=
  √(Fintype.card V : ℝ) • recordMap X Y p c m y i

theorem record_fit_scaled [Nonempty V] (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hsum : ∀ z i, ∑ y, gram (Y z i y) = gram (X z)) (hp : ∀ z i y, 0 ≤ p z i y)
    (ht : ∀ z i y, (gram (Y z i y)).trace.re = p z i y * (gram (X z)).trace.re) :
    (∀ y, SingleCap (scaledRecordMap X Y p c m y) (3*c) ∧
      RightCap (scaledRecordMap X Y p c m y) (3*c*m)) ∧
    (𝔼 y, ∑ i, hs (√(Fintype.card V : ℝ) • recordTarget Y y i -
      sampleColumns X * scaledRecordMap X Y p c m y i)) ≤
      8 * (∑ z, ∑ i, recordInformation (X z) (Y z i) (p z i)) +
        8 * ∑ z, recordBadMass (Y z) (p z) c m := by
  constructor
  · intro y
    unfold scaledRecordMap recordMap
    simp only [← blockDiagonal_smul]
    exact block_caps _ (fun z => clipped_caps_scaled (X z) (fun i v => Y z i (some v)) hc hm
      (fun i v => p z i (some v)) y)
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have he (D : Matrix I (K × Z) ℂ) :
      hs (√(Fintype.card V : ℝ) • D) = Fintype.card V * hs D := by
    simp only [hs, mass, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      sq_sqrt hN.le, mul_sum]
  apply le_trans _ (record_fit X Y p hc hm hsum hp ht).2
  simp only [scaledRecordMap, Matrix.mul_smul, ← smul_sub, he, Fintype.expect_eq_sum_div_card,
    ← mul_sum]
  rw [mul_div_cancel_left₀ _ hN.ne', sum_comm]

end Assembly

end
end Collision.CubeRoot.LocalFit
