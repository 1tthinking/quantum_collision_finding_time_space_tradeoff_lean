module

public import Collision.CubeRootScalePath
public import Collision.CubeRootForgetInfo
import Mathlib.Tactic

/-! # Forgetting a sampled address within one query sector

Changing the clipped scales first makes the scale independent of the
record being forgotten. The resulting outputs can then be compared to
the fit on the pooled columns. The blank outcome enters the entropy
terms but is absent from the sum of physical errors.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K A V D : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype V] [Fintype D] [DecidableEq I] [DecidableEq J]
  [DecidableEq K] [DecidableEq D]

/-- Compare the fits using the full sample laws `q d` with the fit
using only the old sample law `p`. The intervening laws `a` and `b d`
add the sector to the conditioning. A pooled column has index `(d,k)`. -/
theorem sample_tag (X : D → Matrix I J ℂ) (Y : A → Option V → D → Matrix I K ℂ)
    (c m : ℝ) (p a : A → Option V → ℝ) (b q : D → A → Option V → ℝ)
    (hsum : ∀ i d, ∑ y, gram (Y i y d) = gram (X d))
    (hp : ∀ i, classicalLaw (p i)) (ha : ∀ i, classicalLaw (a i))
    (hb : ∀ d i, classicalLaw (b d i)) (hq : ∀ d i, classicalLaw (q d i))
    (hap : ∀ i, classicalSupported (a i) (p i))
    (hba : ∀ d i, classicalSupported (b d i) (a i))
    (hbq : ∀ d i, classicalSupported (b d i) (q d i)) :
    (∑ i, ∑ y, ∑ d, hs (
      X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => q d j (some v)) y i -
      (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
        (fun j v => p j (some v)) y i).submatrix id (Prod.mk d))) ≤
      1014 * (∑ d, (∑ i, (classicalRelative (a i) (p i) + classicalRelative (b d i) (a i) +
        classicalRelative (b d i) (q d i))) * hs (X d)) +
      16 * ∑ i, forgetInfo X (Y i) := by
  let F (d : D) (r : A → Option V → ℝ) (i : A) (y : V) :=
    X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => r j (some v)) y i
  let P (i : A) (y : V) (d : D) :=
    (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
      (fun j v => p j (some v)) y i).submatrix id (Prod.mk d)
  let cost (d : D) := (∑ i, (classicalRelative (a i) (p i) + classicalRelative (b d i) (a i) +
    classicalRelative (b d i) (q d i))) * hs (X d)
  have hscl : (∑ i, ∑ y, ∑ d, hs (F d p i y - F d (q d) i y)) ≤ 507 * ∑ d, cost d := by
    have h (d : D) : (∑ y, ∑ i, hs (F d p i y - F d (q d) i y)) ≤ 507 * cost d := by
      unfold cost
      rw [← mul_assoc]
      exact clipped_scale_path (X d) (fun j v => Y j (some v) d) (X d) c m p a (b d) (q d)
        hp ha (hb d) (hq d) hap (hba d) (hbq d)
    rw [Finset.mul_sum]
    apply le_trans _ (sum_le_sum fun d _ => h d)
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

end
end Collision.CubeRoot.LocalFit
