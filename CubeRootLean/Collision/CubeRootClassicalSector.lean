module

public import Collision.CubeRootSparseEntropy
public import Collision.CubeRootScalarForget
import Mathlib.Tactic

/-! # Price of conditioning the clipped probabilities on a sector

Use the same forgetting bound as for a quantum work register, with
the work coordinates moved to the columns. The resulting information
loss is a sum of scalar relative entropies. Only the nonpooled sectors
pay a logarithmic cost.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Real Matrix
open scoped BigOperators Classical ComplexOrder
noncomputable section

variable {I J A V B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype V] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq V] [DecidableEq B]
    (X : Matrix I J ℂ) (ζ : A → J → Option V) (g : I → B)

def sectorRelative (b : A → Bool) (i : A) :=
  ∑ z, ∑ d, hs ((revealColumns (rowsOf X g d) ζ).X b z) *
    classicalRelative ((revealColumns (rowsOf X g d) ζ).prob b z i)
      ((revealColumns X ζ).prob b z i)

omit [Fintype B] [DecidableEq J] [DecidableEq I] [Fintype I] [Fintype J] in
theorem flatten_sector (d : B) :
    restrictColumns (flattenWork X) (fun a => g a.1) d = flattenWork (rowsOf X g d) := rfl

omit [DecidableEq J] [DecidableEq I] in
theorem hs_rows_sum : ∑ d, hs (rowsOf X g d) = hs X := by
  simp_rw [hs_rowsOf]
  rw [blockProb_sum, hs_trace]
  rfl

omit [DecidableEq J] [DecidableEq I] [Fintype B] [Fintype I] in
theorem hs_rows_reveal (b : A → Bool) (z : StringAt A V) (d : B) :
    (revealColumns (rowsOf X g d) ζ).X b z =
      rowsOf ((revealColumns X ζ).X b z) g d := by
  ext a j
  simp only [revealColumns, restrictColumns, rowsOf, of_apply]
  split_ifs <;> rfl

omit [DecidableEq J] [DecidableEq I] [Fintype B] [Fintype I] in
theorem hs_rows_target (b : A → Bool) (z : StringAt A V) (d : B) (i : A) (y : Option V) :
    (revealColumns (rowsOf X g d) ζ).Y b z i y =
      rowsOf ((revealColumns X ζ).Y b z i y) g d := by
  ext a j
  simp only [revealColumns, restrictColumns, rowsOf, of_apply]
  split_ifs <;> rfl

omit [DecidableEq J] [DecidableEq I] in
theorem sectorRelative_eq (b : A → Bool) (i : A) :
    sectorRelative X ζ g b i =
      splitCost (flattenWork X) (fun a j => ζ a j.2) (fun j => g j.1) b i := by
  unfold sectorRelative splitCost
  refine sum_congr rfl fun z _ => ?_
  let R d := revealColumns (rowsOf X g d) ζ
  let U d := (R d).X b z
  let Y y d := (R d).Y b z i y
  have hx : hs (pool U) = hs ((revealColumns X ζ).X b z) := by
    simp only [hs_pool, U, R, hs_rows_reveal, hs_rows_sum]
  have hy y : hs (pool (Y y)) = hs ((revealColumns X ζ).Y b z i y) := by
    simp only [hs_pool, Y, R, hs_rows_target, hs_rows_sum]
  have hf := forgetInfo_flattenWork U Y (fun d => (R d).total b z i)
  simp_rw [hy, hx] at hf
  unfold Reveal.prob
  simp only [gram, ← hs_trace]
  exact hf

theorem sampled_sectorRelative {ε a : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 < a)
    (s : I → Option B) :
    sampleCost ε (fun b => ∑ i, sectorRelative X ζ s b i) ≤
      Records.sectorPrice a s (gram X) / ε := by
  simp_rw [sectorRelative_eq]
  apply (sampled_forget_start _ _ _ he he').trans
  apply div_le_div_of_nonneg_right _ he.le
  have hz : entropy (0 : Matrix Unit Unit ℂ) = 0 := by
    simpa [workPotential] using workPotential_zero Unit
  simp only [splitPrice, splitReveal, revealColumns_start _ _ _ hz, flatten_sector,
    entropy_flattenWork, hs_rowsOf, hs_trace X]
  have h := sparse_entropy ha _ (blockProb_nonneg s (gram_pos X))
  rw [blockProb_sum] at h
  exact h

end
end Collision.CubeRoot.LocalFit
