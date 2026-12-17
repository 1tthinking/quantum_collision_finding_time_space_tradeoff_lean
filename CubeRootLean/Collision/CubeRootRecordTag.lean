module

public import Collision.CubeRootRecordFit
public import Collision.CubeRootWrongTag
public import Collision.CubeRootForgetInfo
import Mathlib.Tactic

/-! # Tag error of the same clipped maps used for the old record

On sectors for which the sample has not erased the physical sign,
the estimate is the sum of the information losses. The tag readout may
depend on the address being predicted. It can ignore the sector of
that address by assigning a constant tag there.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K A V Z B D : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype V] [Fintype Z] [Fintype B] [Fintype D]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq Z]
  [DecidableEq B] [DecidableEq D]

def recordLoss (g : I → B) (X : Matrix I J ℂ) (Y : Option V → Matrix I K ℂ) :=
  (∑ y, pinchCost g (gram (Y y))) - pinchCost g (gram X)

theorem tag_block (X : Matrix I J ℂ) (Y : Option V → Matrix I K ℂ)
    (u : V → ℝ) (hu : ∀ y, 0 ≤ u y) (hsum : ∑ y, gram (Y y) = gram X)
    {g : I → B} {tag : I → D} {readX : B → J → D} {read : B → K → D}
    (hx : Correct g tag readX X) (hy : ∀ y, Correct g tag read (Y y)) :
    (∑ y, hs (wrong g tag read (X * average X (Y (some y)) (u y)))) ≤
      8 * recordLoss g X Y := by
  let v : Option V → ℝ := fun o => o.elim 0 u
  have hv : ∀ o, 0 ≤ v o := by rintro (_|y); exact le_rfl; exact hu y
  apply le_trans _ (wrong_ensemble Y v hv hsum (right_of_gram_sum X Y hsum) hx hy)
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Resolvent.mass_nonneg _)

variable (X : Z → Matrix I J ℂ) (Y : Z → A → Option V → Matrix I K ℂ)
    (p : Z → A → Option V → ℝ) (c m : ℝ)

omit [DecidableEq J] [Fintype B] [Fintype D] [DecidableEq B] in
theorem scaled_wrong (g : I → B) (tag : I → D) (read : Z → B → K → D) (i : A) (y : V) :
    hs (wrong g tag (fun b k => read k.2 b k.1)
      (sampleColumns X * scaledRecordMap X Y p c m y i)) =
    Fintype.card V * ∑ z, hs (wrong g tag (read z)
      (X z * clipped (X z) (fun j v => Y z j (some v)) c m
        (fun j v => p z j (some v)) y i)) := by
  rw [scaledRecordMap, Matrix.mul_smul, recordMap, sampleColumns_mul]
  have he (W : Z → Matrix I K ℂ) :
      wrong g tag (fun b k => read k.2 b k.1) (√(Fintype.card V : ℝ) • sampleColumns W) =
        √(Fintype.card V : ℝ) • sampleColumns (fun z => wrong g tag (read z) (W z)) := by
    ext a ⟨k,z⟩
    by_cases h : tag a = read z (g a) k <;> simp [wrong,h,sampleColumns]
  rw [he, hs_scale, sq_sqrt (by positivity), hs_sampleColumns]

theorem record_tag_scaled [Nonempty V] (hsum : ∀ z i, ∑ y, gram (Y z i y) = gram (X z))
    {g : I → B} {tag : A → I → D} {readX : A → Z → B → J → D}
    {read : A → Z → B → K → D}
    (hx : ∀ i z, Correct g (tag i) (readX i z) (X z))
    (hy : ∀ i z y, Correct g (tag i) (read i z) (Y z i y)) :
    (𝔼 y, ∑ i, hs (wrong g (tag i) (fun b k => read i k.2 b k.1)
      (sampleColumns X * scaledRecordMap X Y p c m y i))) ≤
      8 * ∑ z, ∑ i, recordLoss g (X z) (Y z i) := by
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.expect_eq_sum_div_card, scaled_wrong, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hN.ne', sum_comm, sum_comm (s := (univ : Finset Z)), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ => ?_
  exact tag_block (X z) (Y z i) _ (fun y => (clipScale_bounds c m _ y i).1)
    (hsum z i) (hx i z) (hy i z)

end
end Collision.CubeRoot.LocalFit
