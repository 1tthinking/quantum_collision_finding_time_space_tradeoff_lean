module

public import Collision.Query
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Reading a signed query tag

The tags are skip, positive and negative. On a linear combination of
tagged vectors, the input is their sum and the output flips the negative
component. Equation (wrong) compares the latter with a fixed query sign.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
open scoped BigOperators
noncomputable section

variable {Q : Type}

def tagSum (u : Q → Option Bool → ℂ) (q : Q) : ℂ :=
  u q none + u q (some false) + u q (some true)

def tagDiff (u : Q → Option Bool → ℂ) (q : Q) : ℂ :=
  u q none + u q (some false) - u q (some true)

theorem tagSum_single (label : Q → Option Bool) (v : Q → ℂ) :
    tagSum (fun q t => if label q = t then v q else 0) = v := by
  funext q
  rcases h : label q with _ | (_ | _) <;> simp [tagSum, h]

theorem tagDiff_single (label : Q → Option Bool) (v : Q → ℂ) :
    tagDiff (fun q t => if label q = t then v q else 0) =
      fun q => (if label q = some true then -1 else 1 : ℂ) * v q := by
  funext q
  rcases h : label q with _ | (_ | _) <;> simp [tagDiff, h]

/-- On an active query sector with prescribed sign `s`, exactly the opposite
tag contributes to the discrepancy. -/
theorem tagDiff_wrong (u : Q → Option Bool → ℂ) (q : Q) (s : Bool) (h : u q none = 0) :
    tagDiff u q - (if s then -1 else 1 : ℂ) * tagSum u q =
      -2 * (if s then -1 else 1 : ℂ) * u q (some (!s)) := by
  cases s <;> simp [tagDiff, tagSum, h] <;> ring

theorem tagDiff_wrong_sq (u : Q → Option Bool → ℂ) (q : Q) (s : Bool) (h : u q none = 0) :
    ‖tagDiff u q - (if s then -1 else 1 : ℂ) * tagSum u q‖^2 =
      4 * ‖u q (some (!s))‖^2 := by
  rw [tagDiff_wrong u q s h]
  cases s <;> simp <;> ring

variable (u : Q → Option Bool → ℂ)

private theorem tagSum_bound (q : Q) :
    ‖tagSum u q‖ ≤ ‖u q none‖ + ‖u q (some false)‖ + ‖u q (some true)‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private theorem tagDiff_bound (q : Q) :
    ‖tagDiff u q‖ ≤ ‖u q none‖ + ‖u q (some false)‖ + ‖u q (some true)‖ :=
  (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

variable [Fintype Q]

private theorem mass_bound {v : Q → ℂ}
    (hv : ∀ q, ‖v q‖ ≤ ‖u q none‖ + ‖u q (some false)‖ + ‖u q (some true)‖) :
    mass v ≤ 3 * ∑ q, mass (u q) := by
  rw [mass, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mass, Fintype.sum_option, Fintype.sum_bool]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hv q) 2).trans
  nlinarith only [sq_nonneg (‖u q none‖ - ‖u q (some false)‖),
    sq_nonneg (‖u q none‖ - ‖u q (some true)‖),
    sq_nonneg (‖u q (some false)‖ - ‖u q (some true)‖)]

private theorem mass_bound_of_separate {v : Q → ℂ}
    (hv : ∀ q, ‖v q‖ ≤ ‖u q none‖ + ‖u q (some false)‖ + ‖u q (some true)‖)
    (h : ∀ q, u q none = 0 ∨ u q (some false) = 0 ∧ u q (some true) = 0) :
    mass v ≤ 2 * ∑ q, mass (u q) := by
  rw [mass, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [mass, Fintype.sum_option, Fintype.sum_bool]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hv q) 2).trans
  rcases h q with hq | ⟨hp, hn⟩
  · simp only [hq, norm_zero]
    nlinarith only [sq_nonneg (‖u q (some false)‖ - ‖u q (some true)‖)]
  · simp only [hp, hn, norm_zero]
    nlinarith only [sq_nonneg ‖u q none‖]

theorem mass_tagSum_le : mass (tagSum u) ≤ 3 * ∑ q, mass (u q) :=
  mass_bound u (tagSum_bound u)

theorem mass_tagDiff_le : mass (tagDiff u) ≤ 3 * ∑ q, mass (u q) :=
  mass_bound u (tagDiff_bound u)

/-- When a basis coordinate is either skipped or active, the decoder
has squared operator norm at most two. -/
theorem mass_tagSum_le_of_separate
    (h : ∀ q, u q none = 0 ∨ u q (some false) = 0 ∧ u q (some true) = 0) :
    mass (tagSum u) ≤ 2 * ∑ q, mass (u q) :=
  mass_bound_of_separate u (tagSum_bound u) h

theorem mass_tagDiff_le_of_separate
    (h : ∀ q, u q none = 0 ∨ u q (some false) = 0 ∧ u q (some true) = 0) :
    mass (tagDiff u) ≤ 2 * ∑ q, mass (u q) :=
  mass_bound_of_separate u (tagDiff_bound u) h

end
end Collision.CubeRoot
