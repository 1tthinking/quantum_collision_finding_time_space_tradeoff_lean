module

public import Collision.Influence

/-! Summing the two possible changed address sectors over ordered pairs. -/

@[expose] public section
namespace Collision.Query
open Finset
open scoped BigOperators

variable {X Y Q I : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype I]

/-- Forgetting the distinctness constraint can only increase a nonnegative sum. -/
theorem sum_pairs_le (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ p : AddressPair X, f p.left p.right ≤ ∑ x, ∑ y, f x y := by
  let e : AddressPair X ↪ X × X :=
    ⟨fun p => (p.left,p.right), by rintro ⟨x,y,h⟩ ⟨x',y',h'⟩ hxy; simpa using hxy⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p : X × X => f p.1 p.2)
    (subset_univ (univ.map e)) (fun p _ _ => hf _ _)
  rw [sum_map, Fintype.sum_prod_type] at h
  exact h

/-- Each address-sector mass is charged once for each ordered-pair orientation. -/
theorem pair_sector_sum_le (O : Query X Y Q) (v : X → I → Q → ℂ) :
    ∑ p : AddressPair X, ∑ h, (O.sector p.left (v p.right h) + O.sector p.right (v p.left h)) ≤
      2 * ∑ i, ∑ h, mass (v i h) := by
  have hn (x j : X) (h : I) : 0 ≤ O.sector x (v j h) :=
    sum_nonneg fun q _ => by split <;> positivity
  refine (sum_pairs_le _ (fun i j => sum_nonneg fun h _ => add_nonneg (hn i j h) (hn j i h))).trans ?_
  simp_rw [sum_add_distrib]
  have h : (∑ i, ∑ j, ∑ h, O.sector j (v i h)) ≤ ∑ i, ∑ h, mass (v i h) := by
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    exact sum_le_sum fun j _ => O.sum_sector_le _
  rw [sum_comm (f := fun i j => ∑ h, O.sector i (v j h))]
  linarith

end Collision.Query
