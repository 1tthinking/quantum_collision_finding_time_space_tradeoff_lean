module

public import Collision.CubeRootSectorRefit
public import Collision.CubeRootPoolBudget
import Mathlib.Tactic

/-! # Comparing sampled fits before decoding

First refit the rows in each group at the original probability scales.
If the address of a group was sampled, pool its labels and fit once at
the pooled sector scales. Reinsert the split columns at their original
strings before measuring the difference.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Function
open scoped BigOperators Classical
noncomputable section

variable {I J A V B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype V] [Fintype B]
    [DecidableEq A] [DecidableEq V] [DecidableEq B] [DecidableEq I] [DecidableEq J]

def fitAt (P : Matrix I J ℂ) (Y : A → Option V → Matrix I J ℂ)
    (p : A → Option V → ℝ) (c m : ℝ) (i : A) (y : V) :=
  P * clipped P (fun a v => Y a (some v)) c m (fun a v => p a (some v)) y i

variable (X : Matrix I J ℂ) (ζ : A → J → Option V) (g : I → Option B)
  (addr : B → A) (c m : ℝ) (U : A → Bool) (i : A) (y : V) (u : B)

def fullFit : Matrix I (J × StringAt A V) ℂ :=
  let R := revealColumns X ζ
  sampleColumns fun z => fitAt (R.X U z) (R.Y U z) (R.prob U z) c m i y

def rowFit : Matrix I (J × StringAt A V) ℂ :=
  let S := revealColumns (rowsOf X g (some u)) ζ
  let R := revealColumns X ζ
  sampleColumns fun z => fitAt (S.X U z) (S.Y U z) (R.prob U z) c m i y

def pooledFitAt (j : A) (z : StringAt A V) : Matrix I (Option V × J) ℂ :=
  let S := splitReveal X (omitLabel ζ j) (ζ j)
  let P := fun d => (S d).X U z
  let Y := fun a v d => (S d).Y U z a v
  fitAt (pool P) (fun a v => pool (Y a v)) (poolLaw P Y) c m i y

def groupFit : Matrix I (J × StringAt A V) ℂ :=
  if U (addr u) then
    sampleColumns fun z : StringAt A V =>
      (pooledFitAt (rowsOf X g (some u)) ζ c m U i y (addr u)
        (update z (addr u) none)).submatrix id (Prod.mk (z (addr u)))
  else rowFit X ζ g c m U i y u

private theorem move_last {L N T : Type} [Fintype L] [Fintype N] [Fintype T]
    (f : L → N → T → ℝ) :
    (∑ l, ∑ n, ∑ t, f l n t) = ∑ t, ∑ l, ∑ n, f l n t := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem move_first {L N T P : Type}
    [Fintype L] [Fintype N] [Fintype T] [Fintype P] (f : L → N → T → P → ℝ) :
    (∑ l, ∑ n, ∑ t, ∑ p, f l n t p) = ∑ p, ∑ l, ∑ n, ∑ t, f l n t p := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => move_last _

theorem rowFit_bound :
    (∑ i, ∑ y, ∑ u, hs (rowsOf (fullFit X ζ c m U i y) g (some u) -
      rowFit X ζ g c m U i y u)) ≤ 8 * (revealColumns X ζ).loss g U := by
  let R := revealColumns X ζ
  let p z a v := R.prob U z a (some v)
  let e (i : A) (y : V) (u : B) (z : StringAt A V) :=
    hs (rowsOf (fitAt (R.X U z) (R.Y U z) (R.prob U z) c m i y) g (some u) -
      fitAt (rowsOf (R.X U z) g (some u)) (fun a v => rowsOf (R.Y U z a v) g (some u))
        (R.prob U z) c m i y)
  have he (i y u) : hs (rowsOf (fullFit X ζ c m U i y) g (some u) -
      rowFit X ζ g c m U i y u) = ∑ z, e i y u z := by
    unfold rowFit fullFit fitAt
    simp only [hs_rows_reveal, hs_rows_target]
    exact hs_sampleColumns (fun z =>
      rowsOf (fitAt (R.X U z) (R.Y U z) (R.prob U z) c m i y) g (some u) -
      fitAt (rowsOf (R.X U z) g (some u)) (fun a v => rowsOf (R.Y U z a v) g (some u))
        (R.prob U z) c m i y)
  simp_rw [he]
  rw [move_first e, Reveal.loss, Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (refit_bound (R.X U z) (R.Y U z i) g
    (fun y => clipScale c m (p z) y i) (fun y => (clipScale_bounds _ _ _ _ _).1)
    (R.total U z i))
  refine sum_le_sum fun y _ => ?_
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (by unfold hs mass; positivity)

omit [Fintype B] in
theorem rowFit_pooled (h : U (addr u) = true) :
    (∑ i, ∑ y, hs (rowFit X ζ g c m U i y u - groupFit X ζ g addr c m U i y u)) ≤
      poolLoss X (omitLabel ζ (addr u)) g (some u) c m (ζ (addr u)) U := by
  let j := addr u
  let D := rowsOf X g (some u)
  let S := revealColumns D ζ
  let R := revealColumns X ζ
  let W := splitReveal D (omitLabel ζ j) (ζ j)
  let T := splitReveal X (omitLabel ζ j) (ζ j)
  let out (i : A) (y : V) (z : StringAt A V) (d : Option V) :=
    (pooledFitAt D ζ c m U i y j z).submatrix id (Prod.mk d)
  let diff (i : A) (y : V) (z : StringAt A V) :=
    fitAt (S.X U z) (S.Y U z) (R.prob U z) c m i y - out i y (update z j none) (z j)
  have he (i y) : hs (rowFit X ζ g c m U i y u - groupFit X ζ g addr c m U i y u) =
      ∑ z, hs (diff i y z) := by
    rw [groupFit, ite_eq_left h]
    exact hs_sampleColumns (diff i y)
  simp_rw [he]
  refine le_trans ?_ (le_of_eq (move_last (fun i y z => ∑ d,
    hs (fitAt ((W d).X U z) ((W d).Y U z) ((T d).prob U z) c m i y - out i y z d))))
  refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
  rw [← slot_sum j (fun z => hs (diff i y z))]
  refine sum_le_sum fun z _ => sum_le_sum fun d _ => ?_
  split
  · rename_i hz
    have hp : (T d).prob U z = R.prob U (update z j d) := by
      funext a v
      simp only [Reveal.prob, T, R, omitLabel_X X ζ j U h, omitLabel_Y X ζ j U h,
        hz, ↓reduceIte]
    rw [hp]
    dsimp only [diff, W]
    simp only [update_self, update_idem, (show update z j none = z by
      rw [← hz, update_eq_self]), omitLabel_X D ζ j U h, omitLabel_Y_all D ζ j U h,
      hz, ↓reduceIte]
    exact le_rfl
  · unfold hs mass
    positivity

theorem groupFit_bound :
    (∑ i, ∑ y, ∑ u, hs (rowFit X ζ g c m U i y u - groupFit X ζ g addr c m U i y u)) ≤
      groupCost X ζ g addr c m U := by
  rw [move_last, groupCost]
  refine sum_le_sum fun u _ => ?_
  split
  · exact rowFit_pooled X ζ g addr c m U u ‹_›
  · rename_i h
    simp [groupFit, h, hs, mass]

theorem pool_refit_bound :
    (∑ i, ∑ y, ∑ u, hs (rowsOf (fullFit X ζ c m U i y) g (some u) -
      groupFit X ζ g addr c m U i y u)) ≤
      2 * (groupCost X ζ g addr c m U + 8 * (revealColumns X ζ).loss g U) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (groupFit_bound X ζ g addr c m U) (rowFit_bound X ζ g c m U)) (by norm_num))
  simp only [← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun y _ => sum_le_sum fun u _ => ?_
  apply le_trans _ (hs_add_le _ _)
  rw [add_comm, sub_add_sub_cancel]

end
end Collision.CubeRoot.LocalFit
