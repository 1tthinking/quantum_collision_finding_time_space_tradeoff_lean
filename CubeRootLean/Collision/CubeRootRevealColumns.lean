module

public import Collision.CubeRootReveal
import Mathlib.Tactic

/-! # Revealing coordinates by restricting the columns of a matrix

A column determines a record at each address. Observing a sample retains
one matrix per string and zeros the columns inconsistent with that string.
The remaining information can then be read from any unsampled coordinate.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Function
open scoped BigOperators
noncomputable section

variable {A V I J L : Type} [Fintype J] [DecidableEq L]
  (X : Matrix I J ℂ)

/-- Retain columns with the specified label, zeroing all others. -/
def restrictColumns (label : J → L) (v : L) : Matrix I J ℂ :=
  Matrix.of fun i j => if label j = v then X i j else 0

/-- The Gram matrix splits exactly over a partition of the columns. -/
theorem restrictColumns_gram [Fintype L] (label : J → L) :
    (∑ v, gram (restrictColumns X label v)) = gram X := by
  ext i k
  simp only [gram, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    restrictColumns, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (label j)]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  · simp

omit [Fintype J] in
theorem restrictColumns_const (v w : L) :
    restrictColumns X (fun _ => v) w = if w = v then X else 0 := by
  ext i j
  by_cases h : w = v
  · simp [restrictColumns, h]
  · simp [restrictColumns, h, Ne.symm h]

variable [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
  (ζ : A → J → Option V)

/-- A string stores only the sampled labels. Elsewhere it is blank. -/
def sampledString (b : A → Bool) (j : J) : StringAt A V :=
  fun i => if b i then ζ i j else none

/-- The extra label revealed at i. A previously sampled address carries
only a blank when queried a second time. -/
def extraLabel (b : A → Bool) (i : A) (j : J) : Option V :=
  if b i then none else ζ i j

omit [Fintype A] [Fintype J] [Fintype V] [DecidableEq V] in
private theorem string_step (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V)
    (hi : b i = false) (hz : z i = none) (j : J) :
    sampledString ζ (update b i true) j = update z i y ↔
      sampledString ζ b j = z ∧ extraLabel ζ b i j = y := by
  constructor
  · intro h
    constructor
    · funext k
      by_cases hk : k = i
      · simp [hk, sampledString, hi, hz]
      · simpa [sampledString, update_of_ne hk] using congrFun h k
    · simpa [sampledString, extraLabel, hi] using congrFun h i
  · rintro ⟨h, h'⟩
    funext k
    by_cases hk : k = i
    · simpa [hk, sampledString, extraLabel, hi] using h'
    · simpa [sampledString, update_of_ne hk] using congrFun h k

omit [Fintype V] [Fintype J] in
theorem restrictColumns_next (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V)
    (hi : b i = false) :
    restrictColumns (restrictColumns X (sampledString ζ b) z) (extraLabel ζ b i) y =
      if z i = none then restrictColumns X (sampledString ζ (update b i true)) (update z i y)
      else 0 := by
  ext k j
  by_cases hz : z i = none
  · rw [ite_eq_left hz]
    simp only [restrictColumns, of_apply, string_step ζ b z i y hi hz j]
    split_ifs <;> simp_all
  · have hne : sampledString ζ b j ≠ z := by
      intro h
      exact hz (by rw [← h]; simp [sampledString, hi])
    simp [restrictColumns, hz, hne]

omit [Fintype V] [Fintype J] [DecidableEq A] in
theorem restrictColumns_sampled (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V)
    (hi : b i = true) :
    restrictColumns (restrictColumns X (sampledString ζ b) z) (extraLabel ζ b i) y =
      if y = none then restrictColumns X (sampledString ζ b) z else 0 := by
  have h : extraLabel ζ b i = fun _ => none := by funext j; simp [extraLabel, hi]
  rw [h, restrictColumns_const]

/-- A concrete record ensemble, with no enlargement of the column type. -/
def revealColumns : Reveal A V I J J where
  X b z := restrictColumns X (sampledString ζ b) z
  Y b z i y := restrictColumns (restrictColumns X (sampledString ζ b) z) (extraLabel ζ b i) y
  total _ _ _ := restrictColumns_gram _ _
  next b z i y hi := by
    rw [restrictColumns_next X ζ b z i y hi, apply_ite gram]
    simp [gram]
  sampled b z i y hi := by
    rw [restrictColumns_sampled X ζ b z i y hi, apply_ite gram]
    simp [gram]

theorem revealColumns_partition (b : A → Bool) :
    ∑ z, gram ((revealColumns X ζ).X b z) = gram X :=
  restrictColumns_gram X (sampledString ζ b)

/-- The empty sample has a single nonzero candidate string. -/
theorem revealColumns_start (f : Matrix I I ℂ → ℝ) (hf : f 0 = 0) :
    (revealColumns X ζ).potential f (fun _ => false) = f (gram X) := by
  have he : sampledString ζ (fun _ => false) = fun _ _ => none := by
    funext j i
    simp [sampledString]
  have hz : gram (0 : Matrix I J ℂ) = 0 := by simp [gram]
  simp only [Reveal.potential, revealColumns, he, restrictColumns_const, apply_ite gram,
    apply_ite f, hz, hf, sum_ite_eq', mem_univ, ite_true]

end
end Collision.CubeRoot.LocalFit
