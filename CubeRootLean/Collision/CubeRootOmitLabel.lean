module

public import Collision.CubeRootSampleForget
import Mathlib.Tactic

/-! # Separating one sampled label from the other records

When address j is sampled, splitting off its label and filling the
vacated slot with a blank gives an exact reindexing of the sample.
The same equality holds for the additional label at any address,
including j itself.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Function
open scoped BigOperators Classical
noncomputable section

variable {I I' J A V : Type} [DecidableEq A]

def omitLabel (ζ : A → J → Option V) (j : A) : A → J → Option V :=
  update ζ j (fun _ => none)

variable (X : Matrix I J ℂ) (X' : Matrix I' J ℂ) (ζ : A → J → Option V)
  (j : A) (b : A → Bool) (hb : b j = true)

include hb

private theorem omitLabel_string (z : StringAt A V) (d : Option V) (k : J) :
    sampledString (omitLabel ζ j) b k = z ∧ ζ j k = d ↔
      z j = none ∧ sampledString ζ b k = update z j d := by
  constructor
  · rintro ⟨h,hd⟩
    constructor
    · rw [← h]
      simp [sampledString, omitLabel, hb]
    · funext i
      by_cases hi : i = j
      · simp [hi, sampledString, hb, hd]
      · simpa [sampledString, omitLabel, update_of_ne hi] using congrFun h i
  · rintro ⟨hz,h⟩
    constructor
    · funext i
      by_cases hi : i = j
      · simp [hi, sampledString, omitLabel, hb, hz]
      · simpa [sampledString, omitLabel, update_of_ne hi] using congrFun h i
    · simpa [sampledString, hb] using congrFun h j

theorem omitLabel_extra (i : A) :
    extraLabel (omitLabel ζ j) b i = extraLabel ζ b i := by
  funext k
  by_cases hi : i = j
  · simp [extraLabel, hi, hb]
  · simp only [extraLabel, omitLabel, update_of_ne hi]

variable [Fintype J] [Fintype A] [Fintype V] [DecidableEq V]

theorem omitLabel_X (z : StringAt A V) (d : Option V) :
    (splitReveal X (omitLabel ζ j) (ζ j) d).X b z =
      if z j = none then (revealColumns X ζ).X b (update z j d) else 0 := by
  ext r k
  have h := omitLabel_string ζ j b hb z d k
  by_cases hz : z j = none <;>
    simp only [splitReveal, revealColumns, restrictColumns, of_apply, hz, ↓reduceIte, Matrix.zero_apply] <;>
    split_ifs <;> first | rfl | tauto

theorem omitLabel_Y (z : StringAt A V) (d : Option V) (i : A) (y : Option V) :
    (splitReveal X (omitLabel ζ j) (ζ j) d).Y b z i y =
      if z j = none then (revealColumns X ζ).Y b (update z j d) i y else 0 := by
  change restrictColumns ((splitReveal X (omitLabel ζ j) (ζ j) d).X b z)
    (extraLabel (omitLabel ζ j) b i) y = _
  rw [omitLabel_X X ζ j b hb, omitLabel_extra ζ j b hb]
  by_cases hz : z j = none
  · rw [ite_eq_left hz, ite_eq_left hz]
    rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    ext r k
    simp [restrictColumns]

theorem omitLabel_Y_all (z : StringAt A V) (d : Option V) :
    (splitReveal X (omitLabel ζ j) (ζ j) d).Y b z =
      if z j = none then (revealColumns X ζ).Y b (update z j d) else 0 := by
  funext i y
  rw [omitLabel_Y X ζ j b hb]
  by_cases hz : z j = none <;> simp [hz]

theorem omitLabel_sum (f : Matrix I J ℂ → (A → Option V → Matrix I J ℂ) → ℝ)
    (h0 : f 0 0 = 0) :
    (∑ z, ∑ d, f ((splitReveal X (omitLabel ζ j) (ζ j) d).X b z)
      ((splitReveal X (omitLabel ζ j) (ζ j) d).Y b z)) =
    ∑ z, f ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z) := by
  rw [← slot_sum j (fun z => f ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z))]
  refine sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  rw [omitLabel_X X ζ j b hb, omitLabel_Y_all X ζ j b hb]
  split <;> simp [h0]

theorem omitLabel_sum₂ (f : Matrix I J ℂ → (A → Option V → Matrix I J ℂ) →
    Matrix I' J ℂ → (A → Option V → Matrix I' J ℂ) → ℝ) (h0 : f 0 0 0 0 = 0) :
    (∑ z, ∑ d, f ((splitReveal X (omitLabel ζ j) (ζ j) d).X b z)
      ((splitReveal X (omitLabel ζ j) (ζ j) d).Y b z)
      ((splitReveal X' (omitLabel ζ j) (ζ j) d).X b z)
      ((splitReveal X' (omitLabel ζ j) (ζ j) d).Y b z)) =
    ∑ z, f ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z)
      ((revealColumns X' ζ).X b z) ((revealColumns X' ζ).Y b z) := by
  rw [← slot_sum j (fun z => f ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z)
    ((revealColumns X' ζ).X b z) ((revealColumns X' ζ).Y b z))]
  refine sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  rw [omitLabel_X X ζ j b hb, omitLabel_Y_all X ζ j b hb,
    omitLabel_X X' ζ j b hb, omitLabel_Y_all X' ζ j b hb]
  split <;> simp [h0]

end
end Collision.CubeRoot.LocalFit
