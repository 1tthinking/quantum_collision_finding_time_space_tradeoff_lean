module

public import Collision.CubeRootClassicalSector
public import Collision.CubeRootNullTag
import Mathlib.Tactic

/-! # Conditioning on a row group

Restriction to a sector cannot create a new record outcome. A group
of positive mass therefore has a legitimate law supported on the
unconditional law of the same block.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real
open scoped BigOperators Classical
noncomputable section

variable {I J A V B D : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype V] [Fintype B]
    [Fintype D] [DecidableEq A] [DecidableEq V] [DecidableEq B] [DecidableEq D]
    (X : Matrix I J ℂ) (ζ : A → J → Option V) (g : I → B)

omit [Fintype B] in
theorem hs_rows_le (u : B) : hs (rowsOf X g u) ≤ hs X := by
  refine sum_le_sum fun r _ => sum_le_sum fun k _ => ?_
  by_cases h : g r = u
  · simp [rowsOf,h]
  · simp [rowsOf,h]

def relBlock (U : Matrix I J ℂ) (Y : A → Option V → Matrix I J ℂ)
    (U' : Matrix I J ℂ) (Y' : A → Option V → Matrix I J ℂ) :=
  ∑ i, hs U' * classicalRelative (fun y => hs (Y' i y) / hs U')
    (fun y => hs (Y i y) / hs U)

omit [Fintype B] [DecidableEq A] [DecidableEq V] in
theorem relBlock_nonneg (u : B) (Y : A → Option V → Matrix I J ℂ)
    (Z : A → Option V → Matrix I J ℂ)
    (hY : ∀ i, ∑ y, gram (Y i y) = gram X)
    (hZ : ∀ i, ∑ y, gram (Z i y) = gram (rowsOf X g u))
    (he : ∀ i y, Z i y = rowsOf (Y i y) g u) :
    0 ≤ relBlock X Y (rowsOf X g u) Z := by
  by_cases h : hs (rowsOf X g u) = 0
  · simp [relBlock, h]
  have hp : 0 < hs (rowsOf X g u) :=
    lt_of_le_of_ne (by unfold hs mass; positivity) (Ne.symm h)
  have ht := hp.trans_le (hs_rows_le X g u)
  refine sum_nonneg fun i _ => mul_nonneg hp.le ?_
  apply le_trans _ (hellinger_classical _ _ (classicalLaw_of_hs _ _ (hZ i) hp)
    (classicalLaw_of_hs _ _ (hY i) ht) ?_)
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · intro y hy
    have hy' := (div_eq_zero_iff.mp hy).resolve_right ht.ne'
    dsimp only
    rw [he, le_antisymm ((hs_rows_le (Y i y) g u).trans_eq hy') (by unfold hs mass; positivity),
      zero_div]

theorem relBlock_bound (s : Option B → Prop) [DecidablePred s]
    (f : I → Option B) (b : A → Bool) :
    (∑ u : Option B, if s u then
      ∑ z, relBlock ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z)
        ((revealColumns (rowsOf X f u) ζ).X b z) ((revealColumns (rowsOf X f u) ζ).Y b z)
      else 0) ≤ ∑ i, sectorRelative X ζ f b i := by
  let W (u : Option B) (z : StringAt A V) :=
    relBlock ((revealColumns X ζ).X b z) ((revealColumns X ζ).Y b z)
      ((revealColumns (rowsOf X f u) ζ).X b z) ((revealColumns (rowsOf X f u) ζ).Y b z)
  have hp (u z) : 0 ≤ W u z := by
    unfold W
    rw [hs_rows_reveal]
    apply relBlock_nonneg _ f u _ _ ((revealColumns X ζ).total b z) _
      (hs_rows_target X ζ f b z u)
    rw [← hs_rows_reveal]
    exact (revealColumns _ _).total b z
  apply le_trans (b := ∑ u, ∑ z, W u z)
  · refine sum_le_sum fun u _ => ?_
    split
    · exact le_rfl
    · exact sum_nonneg fun z _ => hp u z
  unfold W relBlock sectorRelative Reveal.prob
  simp only [gram, ← hs_trace]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

omit [Fintype I] [Fintype B] [Fintype D] in
theorem split_rows_X (ℓ : J → D) (u : B) (b : A → Bool) (z : StringAt A V) (d : D) :
    (splitReveal (rowsOf X g u) ζ ℓ d).X b z =
      rowsOf ((splitReveal X ζ ℓ d).X b z) g u := by
  ext a j
  simp only [splitReveal,revealColumns,restrictColumns,of_apply,rowsOf]
  split_ifs <;> rfl

omit [Fintype I] [Fintype B] [Fintype D] in
theorem split_rows_Y (ℓ : J → D) (u : B) (b : A → Bool) (z : StringAt A V) (d : D)
    (i : A) (y : Option V) :
    (splitReveal (rowsOf X g u) ζ ℓ d).Y b z i y =
      rowsOf ((splitReveal X ζ ℓ d).Y b z i y) g u := by
  ext a j
  simp only [splitReveal,revealColumns,restrictColumns,of_apply,rowsOf]
  split_ifs <;> rfl

end
end Collision.CubeRoot.LocalFit
