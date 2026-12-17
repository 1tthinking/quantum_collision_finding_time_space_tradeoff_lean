module

public import Collision.CubeRootFitMap
public import Collision.CubeRootBaseSign
public import Collision.CubeRootDecodedSign
import Mathlib.Tactic

/-! # Charging the sign error after decoding

The pooled fit for a group vanishes on columns with the wrong sign at
the queried address. At such a column the original fitted value is the
difference of the fits. The decoding contraction bounds this difference
by the same squared mass on the expanded record columns.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix LocalFit Real
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ}

private theorem tag_difference (F : Mask N) (D : Block N d k b) (P : IntervalBasis D)
    (i y : Fin N) (X : Matrix (WorkRow d k b) (Expanded N k t) ℂ)
    (Z : Fin N × Fin b × Fin (2*N) → Matrix (WorkRow d k b) (Expanded N k t) ℂ)
    (W : Matrix (Expanded N k t) (Index N k t) ℂ) (hw : Contract W)
    (hz : ∀ u r, hiddenSector (workGroup D P) F r = some u →
      ∀ G h, i ≠ u.1 → workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1) →
      (Z u * W) r (G,h) = 0) :
    hs (Projectors.P (fullSector D P F) readAddr (fullWrong D P y) i (X * W)) ≤
      ∑ u, hs (rowsOf X (hiddenSector (workGroup D P) F) (some u) - Z u) := by
  let g := hiddenSector (workGroup D P) F
  let E u := (rowsOf X g (some u) - Z u) * W
  apply le_trans (b := ∑ u, hs (E u)) _ (sum_le_sum fun _ _ => hw.hs_le _)
  simp only [hs,mass]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rcases a with ⟨G,h⟩
  rw [Projectors.P_apply]
  split
  · rename_i ha
    cases hg : hiddenSector (workGroup D P) F r with
    | none =>
      exact (ha.1 (by rw [group_none F D P r hg]; rfl)).elim
    | some u =>
      rw [(group_sign F D P r u hg).2] at ha
      have hne : i ≠ u.1 := fun h => ha.2.1 (by rw [h]; rfl)
      have hs : workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1) := by
        simpa [fullWrong, wrongAt, Function.update_of_ne (Ne.symm hne)] using ha.2.2
      have he : E u r (G,h) = (X * W) r (G,h) := by
        unfold E
        rw [Matrix.sub_mul, ← rowsOf_mul, Matrix.sub_apply,
          hz u r hg G h hne hs, sub_zero]
        exact ite_eq_left hg
      rw [← he]
      exact single_le_sum (f := fun u => ‖E u r (G,h)‖^2) (fun _ _ => sq_nonneg _) (mem_univ u)
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _

variable [NeZero N]

theorem fitted_tags_of_support (F U : Mask N) (L : Block N d k t) (D : Block N d k b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) (z : DB N) (c m : ℝ)
    (h : ∀ i y u r, hiddenSector (workGroup D P) F r = some u →
      ∀ G h, i ≠ u.1 → workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1) →
      (groupFit (Records.trajectoryBlock L D init P F z) (labels k t F)
        (hiddenSector (workGroup D P) F) Prod.fst c m U i y u *
        leave F U k t i y) r (G,h) = 0) :
    (𝔼 y, ∑ i, hs (Projectors.P (fullSector D P F) readAddr (fullWrong D P y) i
      (slice F z (base L D init P) * fitted F U L D init P z c m y i))) ≤
      2 * Records.signChange L D init P c m F z U := by
  let V := Records.trajectoryBlock L D init P F z
  let g := hiddenSector (workGroup D P) F
  let X := fullFit V (labels k t F) c m U
  let Z := groupFit V (labels k t F) g Prod.fst c m U
  have hp := pool_refit_bound V (labels k t F) g Prod.fst c m U
  apply le_trans _ hp
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hn, mul_comm _ (N:ℝ)]
  conv_rhs => rhs; rw [sum_comm]
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [fitted_full, LinearMap.map_smul_of_tower, hs_scale, Real.sq_sqrt hn.le]
  exact mul_le_mul_of_nonneg_left
    (tag_difference F D P i y (X i y) (Z i y) _ (leave_contract F U k t i y) (h i y)) hn.le

theorem fitted_tags (F U : Mask N) (L : Block N d k t) (D : Block N d k b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) (z : DB N) (c m : ℝ) :
    (𝔼 y, ∑ i, hs (Projectors.P (fullSector D P F) readAddr (fullWrong D P y) i
      (slice F z (base L D init P) * fitted F U L D init P z c m y i))) ≤
      2 * Records.signChange L D init P c m F z U :=
  fitted_tags_of_support F U L D init P z c m (group_correct F U L D init P z c m)

theorem all_tags (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (ε : ℝ) (T : ℕ) (F U : Mask N) :
    (∑ z, 𝔼 y, ∑ i, hs (Projectors.P (fullSector D P F) readAddr (fullWrong D P y) i
      (slice F z (base L D init P) * fitted F U L D init P z (ε⁻¹^2) (ε^3*T) y i))) ≤
      2 * tagCharge L D init P ε T F U := by
  apply (sum_le_sum fun z _ => fitted_tags F U L D init P z (ε⁻¹^2) (ε^3*T)).trans_eq
  rw [← Finset.mul_sum]
  rfl

end
end Collision.CubeRoot.Physical
