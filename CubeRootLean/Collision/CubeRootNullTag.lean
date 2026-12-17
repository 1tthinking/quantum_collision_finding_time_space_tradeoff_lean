module

public import Collision.CubeRootScalarForget
import Mathlib.Tactic

/-! # Tag errors on sectors of arbitrary mass

The pooled and conditional probabilities are ratios of squared norms.
On a sector with zero mass these ratios may all vanish. The zero
matrix contributes no scale error, so no law or support condition
is needed on such sectors.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K A V D : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype V] [Fintype D]
  (X : D → Matrix I J ℂ) (Y : A → Option V → D → Matrix I K ℂ)

def poolLaw (i : A) (y : Option V) := hs (pool (Y i y)) / hs (pool X)
def blockLaw (d : D) (i : A) (y : Option V) := hs (Y i y d) / hs (X d)

theorem classicalLaw_of_hs {L : Type} [Fintype L] (U : Matrix I J ℂ)
    (Z : L → Matrix I K ℂ) (h : ∑ y, gram (Z y) = gram U) (hu : 0 < hs U) :
    classicalLaw (fun y => hs (Z y) / hs U) := by
  refine ⟨fun _ => div_nonneg (by unfold hs mass; positivity) hu.le,?_⟩
  rw [← sum_div, hs_of_gram_sum U Z h, div_self hu.ne']

private theorem null_hs (U : Matrix I J ℂ) (h : hs U = 0) : U = 0 := by
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => Resolvent.mass_nonneg (U i))).mp h i
    (mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖U i j‖)).mp hi j (mem_univ j)))

omit [Fintype A] in
theorem blockLaw_supported (hsum : ∀ i d, ∑ y, gram (Y i y d) = gram (X d))
    (d : D) (i : A) (hd : 0 < hs (X d)) :
    classicalSupported (blockLaw X Y d i) (poolLaw X Y i) := by
  exact classical_support_of_mixture (fun d => hs (X d))
    (fun d y => hs (Y i y d) / hs (X d)) (poolLaw X Y i)
    (fun _ => by unfold hs mass; positivity)
    (fun _ _ => by unfold hs mass; positivity)
    (hs_pool_mix X (Y i) (hsum i)) hd

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq D]
  (c m : ℝ) (q : D → A → Option V → ℝ)
  (hsum : ∀ i d, ∑ y, gram (Y i y d) = gram (X d))
  (hq : ∀ d i, 0 < hs (X d) → classicalLaw (q d i))
  (hbq : ∀ d i, 0 < hs (X d) → classicalSupported (blockLaw X Y d i) (q d i))

include hsum hq hbq

omit [DecidableEq D] in
private theorem null_scale (d : D) :
    (∑ y, ∑ i, hs (
      X d * clipped (X d) (fun j v => Y j (some v) d) c m
        (fun j v => poolLaw X Y j (some v)) y i -
      X d * clipped (X d) (fun j v => Y j (some v) d) c m
        (fun j v => q d j (some v)) y i)) ≤
      507 * ∑ i, hs (X d) * (classicalRelative (blockLaw X Y d i) (poolLaw X Y i) +
        classicalRelative (blockLaw X Y d i) (q d i)) := by
  rcases (show 0 ≤ hs (X d) by unfold hs mass; positivity).eq_or_lt with hz | hd
  · have hx := null_hs (X d) hz.symm
    simp [hx, hs, mass]
  have ht : 0 < hs (pool X) := by
    rw [hs_pool]
    exact hd.trans_le (single_le_sum (f := fun d => hs (X d)) (fun _ _ => by unfold hs mass; positivity) (mem_univ d))
  have ha (i : A) : classicalLaw (poolLaw X Y i) :=
    classicalLaw_of_hs (pool X) (fun y => pool (Y i y)) (pool_gram_sum X (Y i) (hsum i)) ht
  have hb (i : A) : classicalLaw (blockLaw X Y d i) :=
    classicalLaw_of_hs (X d) (fun y => Y i y d) (hsum i d) hd
  have h := clipped_scale_path (X d) (fun j v => Y j (some v) d) (X d) c m
    (poolLaw X Y) (poolLaw X Y) (blockLaw X Y d) (q d) ha ha hb (fun i => hq d i hd)
    (fun _ _ h => h) (fun i => blockLaw_supported X Y hsum d i hd) (fun i => hbq d i hd)
  have he (p : Option V → ℝ) : classicalRelative p p = 0 := by simp [classicalRelative]
  simp only [he, zero_add, ← Finset.mul_sum] at h ⊢
  exact h.trans_eq (by ring)

/-- Comparing the clipped fits with pooled probabilities. The classical
cost includes only the two relative entropies with the conditional
record law as first argument. -/
theorem sample_tag_null :
    (∑ i, ∑ y, ∑ d, hs (
      X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => q d j (some v)) y i -
      (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
        (fun j v => poolLaw X Y j (some v)) y i).submatrix id (Prod.mk d))) ≤
      1014 * (∑ d, ∑ i, hs (X d) *
        (classicalRelative (blockLaw X Y d i) (poolLaw X Y i) +
         classicalRelative (blockLaw X Y d i) (q d i))) +
      16 * ∑ i, forgetInfo X (Y i) := by
  let p := poolLaw X Y
  let F (d : D) (r : A → Option V → ℝ) (i : A) (y : V) :=
    X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => r j (some v)) y i
  let P (i : A) (y : V) (d : D) :=
    (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
      (fun j v => p j (some v)) y i).submatrix id (Prod.mk d)
  let cost (d : D) := ∑ i, hs (X d) *
    (classicalRelative (blockLaw X Y d i) (p i) + classicalRelative (blockLaw X Y d i) (q d i))
  have hscl : (∑ i, ∑ y, ∑ d, hs (F d p i y - F d (q d) i y)) ≤ 507 * ∑ d, cost d := by
    rw [Finset.mul_sum]
    apply le_trans _ (sum_le_sum fun d _ => null_scale X Y c m q hsum hq hbq d)
    rw [sum_comm, sum_comm (s := (univ : Finset D))]
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  have hpool : (∑ i, ∑ y, ∑ d, hs (F d p i y - P i y d)) ≤ 8 * ∑ i, forgetInfo X (Y i) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    let u (y : Option V) := y.elim 0 (fun v => clipScale c m (fun j v => p j (some v)) v i)
    have hu (y) : 0 ≤ u y := by
      cases y with
      | none => exact le_rfl
      | some v => exact (clipScale_bounds c m (fun j v => p j (some v)) v i).1
    have h := average_forget_info X (Y i) (hsum i) u hu
    rw [Fintype.sum_option] at h
    exact (le_add_of_nonneg_left (by unfold hs mass; positivity)).trans h
  have he (i : A) (y : V) (d : D) :
      hs (F d (q d) i y - P i y d) ≤
        2 * (hs (F d p i y - P i y d) + hs (F d p i y - F d (q d) i y)) := by
    simpa only [sub_sub_sub_cancel_left] using
      Resolvent.hs_sub_le (F d p i y - P i y d) (F d p i y - F d (q d) i y)
  change (∑ i, ∑ y, ∑ d, hs (F d (q d) i y - P i y d)) ≤
    1014 * (∑ d, cost d) + 16 * ∑ i, forgetInfo X (Y i)
  refine (sum_le_sum fun i _ => sum_le_sum fun y _ => sum_le_sum fun d _ => he i y d).trans ?_
  simp only [← Finset.mul_sum, sum_add_distrib]
  linarith only [hpool, hscl]

/-- The pooled classical cost is precisely the information of forgetting
after flattening the work register. -/
theorem sample_tag_flat :
    (∑ i, ∑ y, ∑ d, hs (
      X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => q d j (some v)) y i -
      (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
        (fun j v => poolLaw X Y j (some v)) y i).submatrix id (Prod.mk d))) ≤
      1014 * ((∑ i, forgetInfo (fun d => flattenWork (X d))
        (fun y d => flattenWork (Y i y d))) +
        (∑ d, ∑ i, hs (X d) * classicalRelative (blockLaw X Y d i) (q d i))) +
      16 * ∑ i, forgetInfo X (Y i) := by
  apply (sample_tag_null X Y c m q hsum hq hbq).trans_eq
  have he : (∑ d, ∑ i, hs (X d) * classicalRelative (blockLaw X Y d i) (poolLaw X Y i)) =
      ∑ i, forgetInfo (fun d => flattenWork (X d)) (fun y d => flattenWork (Y i y d)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => forgetInfo_flattenWork X (Y i) (hsum i)
  simp only [mul_add, sum_add_distrib, he]

end
end Collision.CubeRoot.LocalFit
