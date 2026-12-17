module

public import Collision.CubeRootDual
public import Collision.CubeRootDualScore
import Mathlib.Tactic

/-! # A feasible partner change and a sector-preserving approximation

The second term of the same resolvent estimate gives an alternative
to the strip argument for one partner. Feasibility is exact, the cost
of the change is charged to the information, and the approximation
error is charged to the information lost in reading the query sector.
The construction makes no joint norm claim over different partners.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {Q P : Matrix I I ℂ} (g : I → B) (hq : Q.PosSemidef) (hp : P.PosSemidef)

theorem baseline_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ baselineGap hq hp s :=
  (err_nonneg hq _).trans (dual_energy_error hq hp hs)

theorem gap_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ gap g hq hp s :=
  (err_nonneg hq _).trans (dual_pinch_error g hq hp hs)

theorem relative_nonneg (hr : supported hq hp) : 0 ≤ relative hq hp := by
  rw [← (baseline_integral hq hp hr).2]
  exact setIntegral_nonneg measurableSet_Ioi (fun s hs => baseline_nonneg hq hp s hs)

theorem drop_nonneg (hr : supported hq hp) (hr' : supported (pinch_pos g hq) (pinch_pos g hp)) :
    0 ≤ drop g hq hp := by
  rw [drop, ← (pinch_integral g hq hp hr hr').2]
  exact setIntegral_nonneg measurableSet_Ioi (fun s hs => gap_nonneg g hq hp s hs)

theorem dual_energy (X : Matrix I J ℂ) (h : (Q + Q - gram X).PosSemidef)
    (hr : supported hq hp) :
    hs ((dual (fit hq hp) - 1) * X) ≤ 18 * relative hq hp := by
  have hc : ContinuousOn (fun s : ℝ => (1/(1+s)) • (1 : Matrix I I ℂ)) (Set.Ioi 0) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hs => (add_pos zero_lt_one hs).ne')).smul continuousOn_const
  obtain ⟨hi, he⟩ := baseline_integral hq hp hr
  have hh := dual_le X h (continuousOn_fit hq hp) hc hi (baseline_nonneg hq hp)
    (fun _ hs => dual_energy_error hq hp hs)
  rwa [he, dual_scalar] at hh

theorem dual_pinch (X : Matrix I J ℂ) (h : (Q + Q - gram X).PosSemidef)
    (hr : supported hq hp) (hr' : supported (pinch_pos g hq) (pinch_pos g hp)) :
    hs ((dual (fit hq hp) - dual (blockFit g hq hp)) * X) ≤ 18 * drop g hq hp := by
  obtain ⟨hi, he⟩ := pinch_integral g hq hp hr hr'
  rw [drop, ← he]
  exact dual_le X h (continuousOn_fit hq hp) (continuousOn_blockFit g hq hp) hi
    (gap_nonneg g hq hp) (fun _ hs => dual_pinch_error g hq hp hs)

omit [DecidableEq I] in
include hq hp in
theorem ker_coin (x : I → ℂ) (hx : coinMiddle Q P *ᵥ x = 0) :
    Q *ᵥ x = 0 ∧ P *ᵥ x = 0 := by
  have he : (Q+P) *ᵥ x = 0 := by
    rw [← coinMiddle_twice, add_mulVec, hx, add_zero]
  have hq' : 0 ≤ star x ⬝ᵥ (Q *ᵥ x) := hq.dotProduct_mulVec_nonneg x
  have hp' : 0 ≤ star x ⬝ᵥ (P *ᵥ x) := hp.dotProduct_mulVec_nonneg x
  have hz := congrArg (star x ⬝ᵥ ·) he
  rw [add_mulVec, dotProduct_add, dotProduct_zero] at hz
  exact ⟨hq.dotProduct_mulVec_zero_iff.mp (le_antisymm
    ((le_add_of_nonneg_right hp').trans_eq hz) hq'), hp.dotProduct_mulVec_zero_iff.mp
    (le_antisymm ((le_add_of_nonneg_left hq').trans_eq hz) hp')⟩

def fullChange (X : Matrix I J ℂ) (Y : Matrix I K ℂ) :=
  dual (fit (coinMiddle_psd (gram_pos X) (gram_pos Y)) (gram_pos Y)) - 1

def sectorChange (X : Matrix I J ℂ) (Y : Matrix I K ℂ) :=
  dual (blockFit g (coinMiddle_psd (gram_pos X) (gram_pos Y)) (gram_pos Y)) - 1

theorem single_partner (X : Matrix I J ℂ) (Y : Matrix I K ℂ) :
    let U := fullChange X Y
    let V := sectorChange g X Y
    pinch g V = V ∧
      (∃ D : Matrix K I ℂ, 1 + U = Y * D) ∧
      hs (U * X) ≤ 36 * coinInfo (gram X) (gram Y) ∧
      hs ((U - V) * X) ≤ 36 * coinLoss g (gram X) (gram Y) := by
  let hx := gram_pos X
  let hy := gram_pos Y
  let hm := coinMiddle_psd hx hy
  have ha : (coinMiddle (gram X) (gram Y) + coinMiddle (gram X) (gram Y) - gram X).PosSemidef := by
    rw [coinMiddle_twice, add_sub_cancel_left]
    exact hy
  have hr := supported_of_ker hm hx (fun x h => (ker_coin hx hy x h).1)
  have hr' := supported_pinch_of_ker hm hx (fun x h => (ker_coin hx hy x h).1) g
  have hs := supported_of_ker hm hy (fun x h => (ker_coin hx hy x h).2)
  have hs' := supported_pinch_of_ker hm hy (fun x h => (ker_coin hx hy x h).2) g
  dsimp only [fullChange, sectorChange]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := dual_fixed g hm hy
    generalize dual (blockFit g hm hy) = V at *
    ext i j
    by_cases he : g i = g j
    · simp [pinch,he]
    · have hn : i ≠ j := fun e => he (congrArg g e)
      have hh := congrArg (fun A : Matrix I I ℂ => A i j) h
      simp [pinch,he] at hh
      simp [pinch,he,Matrix.one_apply,hn,← hh]
  · refine ⟨Yᴴ * dual (solve hm hy), ?_⟩
    rw [add_sub_cancel, dual_factor]
    exact Matrix.mul_assoc Y Yᴴ _
  · apply (dual_energy hm hy X ha hs).trans
    linarith only [relative_nonneg hm hx hr, relative_coin hx hy]
  · rw [sub_sub_sub_cancel_right]
    apply (dual_pinch g hm hy X ha hs hs').trans
    have ht : drop g hm hx + drop g hm hy = 2 * coinLoss g (gram X) (gram Y) :=
      relative_pinch_coin hx hy g
    linarith only [drop_nonneg g hm hx hr hr', ht]

end
end Collision.CubeRoot.LocalFit
