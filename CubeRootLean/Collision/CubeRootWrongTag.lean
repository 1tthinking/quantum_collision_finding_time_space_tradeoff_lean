module

public import Collision.CubeRootAveragePinch
public import Collision.CubeRootEnsembleRelative
import Mathlib.Tactic

/-! # Cost of fitting a column whose query sign is known

The physical column and the group index determine a tag. A pinched
fit preserves that tag. Its distance to the full fit therefore bounds
the wrong-tag component of the full fit, at any clipped scale.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K B D L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype B] [Fintype D]
    [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq B] [DecidableEq D]
    (g : I → B) (tag : I → D)

/-- Different types of columns may use different readings of the group. -/
def Correct (read : B → K → D) (A : Matrix I K ℂ) : Prop :=
  ∀ i k, tag i ≠ read (g i) k → A i k = 0

def wrong (read : B → K → D) (A : Matrix I K ℂ) : Matrix I K ℂ :=
  Matrix.of fun i k => if tag i = read (g i) k then 0 else A i k

variable {g tag} {read : B → K → D} {X : Matrix I J ℂ} {Y : Matrix I K ℂ}

omit [Fintype I] [Fintype K] [Fintype B] [Fintype D] [DecidableEq I] [DecidableEq K]
  [DecidableEq B] [DecidableEq D] in
theorem Correct.of_entry (h : Correct g tag read Y) {i k} (he : Y i k ≠ 0) :
    tag i = read (g i) k := by
  by_contra hn
  exact he (h i k hn)

omit [Fintype I] [Fintype B] [Fintype D] [DecidableEq I] [DecidableEq K] in
theorem Correct.pinch_eq (h : Correct g tag read Y) :
    pinch (fun i => (g i,tag i)) (gram Y) = pinch g (gram Y) := by
  ext i j
  simp only [pinch, Matrix.of_apply, Prod.mk.injEq]
  by_cases he : g i = g j
  · by_cases ht : tag i = tag j
    · simp [he, ht]
    simp only [he, ht, and_false, ite_false, ite_true]
    symm
    rw [gram, Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases h1 : Y i k = 0
    · rw [h1, zero_mul]
    have h2 : Y j k = 0 := h j k fun e => ht ((h.of_entry h1).trans (by rw [he,e]))
    simp [conjTranspose_apply, h2]
  · simp [he]

omit [Fintype B] [Fintype D] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem Correct.mul (h : Correct g tag read Y) {V : Matrix I I ℂ}
    (hv : pinch (fun i => (g i, tag i)) V = V) :
    Correct g tag read (V * Y) := by
  intro i k he
  rw [← hv, Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases ht : (g i, tag i) = (g j, tag j)
  · obtain ⟨hg,hd⟩ := Prod.mk.inj ht
    rw [h j k (by rwa [hg,hd] at he), mul_zero]
  · simp only [pinch, of_apply, ite_eq_right ht, zero_mul]

omit [Fintype B] [Fintype D] [DecidableEq I] [DecidableEq K] [DecidableEq B] in
theorem Correct.wrong_le (h : Correct g tag read Y) (A : Matrix I K ℂ) :
    hs (wrong g tag read A) ≤ hs (A - Y) := by
  unfold hs mass
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  by_cases ht : tag i = read (g i) k
  · simp only [wrong, of_apply, ite_eq_left ht, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · simp [wrong, ht, h i k ht]

omit [DecidableEq J] in
theorem wrong_le_drop {readX : B → J → D} (hx : Correct g tag readX X)
    (hy : Correct g tag read Y) (hr : ∃ R, Y = X * R) {u : ℝ} (hu : 0 < u) :
    hs (wrong g tag read (X * average X Y u)) ≤ 8 * drop g (gram_pos X) (gram_pos Y) := by
  obtain ⟨_,hv,hv'⟩ := average_tag X Y g _ hu hr hx.pinch_eq hy.pinch_eq
  exact ((hy.mul hv).wrong_le _).trans hv'

theorem wrong_le_drop_nonneg {readX : B → J → D} (hx : Correct g tag readX X)
    (hy : Correct g tag read Y) (hr : ∃ R, Y = X * R) {u : ℝ} (hu : 0 ≤ u) :
    hs (wrong g tag read (X * average X Y u)) ≤ 8 * drop g (gram_pos X) (gram_pos Y) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    have hz : average X Y 0 = 0 :=
      norm_le_zero_iff.mp (by simpa using norm_average_le X Y (le_refl (0:ℝ)))
    have hw : wrong g tag read (0 : Matrix I K ℂ) = 0 := by ext; simp [wrong]
    rw [hz, Matrix.mul_zero, hw]
    apply le_trans _ (wrong_le_drop hx hy hr zero_lt_one)
    simp only [hs, mass, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  · exact wrong_le_drop hx hy hr h

/-- The bound summed over an ensemble uses precisely the Jensen gap
for reading the groups, even if the scales were clipped independently. -/
theorem wrong_ensemble (Y : L → Matrix I K ℂ) (u : L → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hsum : ∑ i, gram (Y i) = gram X) (hr : ∀ i, ∃ R, Y i = X * R)
    {readX : B → J → D} (hx : Correct g tag readX X) (hy : ∀ i, Correct g tag read (Y i)) :
    (∑ i, hs (wrong g tag read (X * average X (Y i) (u i)))) ≤
      8 * ((∑ i, pinchCost g (gram (Y i))) - pinchCost g (gram X)) := by
  rw [← relative_pinch_sum (gram_pos X) (fun i => gram_pos (Y i)) hsum g, mul_sum]
  exact sum_le_sum fun i _ => wrong_le_drop_nonneg hx (hy i) (hr i) (hu i)

end
end Collision.CubeRoot.LocalFit
