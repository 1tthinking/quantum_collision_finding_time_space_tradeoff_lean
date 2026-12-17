module

public import Collision.CubeRootSectorLaw
public import Collision.CubeRootOmitLabel
import Mathlib.Tactic

/-! # Comparing a separate fit to a fit forgetting the queried label

On the event that a queried address was sampled, split the sample on
that address. The probability scales of the comparator use the pooled
sector law. The comparison only pays the two forgetting costs and the
information in the sector. There is no change of sampling law.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix Finset Real
open scoped BigOperators Classical
noncomputable section

variable {I J A V B D : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype V] [Fintype B]
    [Fintype D] [DecidableEq A] [DecidableEq V] [DecidableEq B] [DecidableEq D]
    [DecidableEq I] [DecidableEq J]

def poolError (X : D → Matrix I J ℂ) (Y : A → Option V → D → Matrix I J ℂ)
    (c m : ℝ) (q : D → A → Option V → ℝ) :=
  ∑ i, ∑ y, ∑ d, hs (
    X d * clipped (X d) (fun j v => Y j (some v) d) c m (fun j v => q d j (some v)) y i -
    (pool X * clipped (pool X) (fun j v => pool (Y j (some v))) c m
      (fun j v => poolLaw X Y j (some v)) y i).submatrix id (Prod.mk d))

variable (X : Matrix I J ℂ) (ζ : A → J → Option V) (g : I → B) (u : B)
    (c m : ℝ) (ℓ : J → D)

def poolLoss (b : A → Bool) :=
  let S := splitReveal (rowsOf X g u) ζ ℓ
  let R := splitReveal X ζ ℓ
  ∑ z, poolError (fun d => (S d).X b z) (fun i y d => (S d).Y b z i y)
    c m (fun d => (R d).prob b z)

def flatCost (b : A → Bool) :=
  ∑ i, splitCost (flattenWork X) (fun a j => ζ a j.2) (fun j => ℓ j.2) b i

def quantumCost (b : A → Bool) := ∑ i, splitCost X ζ ℓ b i

def relCost (b : A → Bool) :=
  ∑ z, relBlock ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z)
    ((revealColumns (rowsOf X g u) ζ).X b z) ((revealColumns (rowsOf X g u) ζ).Y b z)

omit [Fintype B] in
theorem poolLoss_le (b : A → Bool) :
    poolLoss X ζ g u c m ℓ b ≤
    1014 * (flatCost (rowsOf X g u) ζ ℓ b +
      ∑ z, ∑ d, relBlock ((splitReveal X ζ ℓ d).X b z) ((splitReveal X ζ ℓ d).Y b z)
        ((splitReveal (rowsOf X g u) ζ ℓ d).X b z) ((splitReveal (rowsOf X g u) ζ ℓ d).Y b z)) +
    16 * quantumCost (rowsOf X g u) ζ ℓ b := by
  let S := splitReveal (rowsOf X g u) ζ ℓ
  let R := splitReveal X ζ ℓ
  unfold quantumCost flatCost splitCost
  rw [sum_comm, sum_comm (f := fun i z => forgetInfo
    (fun d => (S d).X b z) (fun y d => (S d).Y b z i y))]
  rw [← sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hp (d) (h : 0 < hs ((S d).X b z)) : 0 < hs ((R d).X b z) := by
    apply h.trans_le
    rw [show (S d).X b z = rowsOf ((R d).X b z) g u from split_rows_X X ζ g ℓ u b z d]
    exact hs_rows_le _ _ _
  let q (d : D) (i : A) (y : Option V) :=
    hs ((R d).Y b z i y) / hs ((R d).X b z)
  have he (d : D) : (R d).prob b z = q d := by
    funext i y
    simp only [q, Reveal.prob, hs_trace, gram]
  have hq (d i) (h : 0 < hs ((S d).X b z)) : classicalLaw (q d i) :=
    classicalLaw_of_hs _ _ ((R d).total b z i) (hp d h)
  have hsupp (d i) (h : 0 < hs ((S d).X b z)) :
      classicalSupported (fun y => hs ((S d).Y b z i y) / hs ((S d).X b z)) (q d i) := by
    intro y hy
    have hz := (div_eq_zero_iff.mp hy).resolve_right (hp d h).ne'
    dsimp only
    have hle : hs ((S d).Y b z i y) ≤ hs ((R d).Y b z i y) := by
      rw [show (S d).Y b z i y = rowsOf ((R d).Y b z i y) g u from
        split_rows_Y X ζ g ℓ u b z d i y]
      exact hs_rows_le _ _ _
    rw [le_antisymm (hle.trans_eq hz) (by unfold hs mass; positivity), zero_div]
  have ht := sample_tag_flat (fun d => (S d).X b z) (fun i y d => (S d).Y b z i y)
    c m q (fun i d => (S d).total b z i) hq hsupp
  have hq' : (fun d => (splitReveal X ζ ℓ d).prob b z) = q := funext he
  rw [hq']
  exact ht

omit [Fintype B] in
theorem poolLoss_omit (j : A) (b : A → Bool) (hb : b j = true) :
    poolLoss X (omitLabel ζ j) g u c m (ζ j) b ≤
      1014 * (flatCost (rowsOf X g u) (omitLabel ζ j) (ζ j) b + relCost X ζ g u b) +
      16 * quantumCost (rowsOf X g u) (omitLabel ζ j) (ζ j) b := by
  apply (poolLoss_le _ _ _ _ _ _ _ _).trans_eq
  rw [omitLabel_sum₂ X (rowsOf X g u) ζ j b hb relBlock (by simp [relBlock, hs, mass])]
  rfl

end
end Collision.CubeRoot.LocalFit
