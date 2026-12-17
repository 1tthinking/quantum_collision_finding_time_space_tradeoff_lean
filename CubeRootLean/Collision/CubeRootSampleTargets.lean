module

public import Collision.CubeRootEncodedRows
import Mathlib.Tactic

/-! # Target mass at the sampled addresses

Each sampled nonblank record contributes its squared amplitude once,
on the unique visible assignment of the full database.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ}

def hit (F U : Mask N) (i : Fin N) (E : DB N) :=
  F i && U i && (E i).isSome

def dropped (V : Matrix (WorkRow d k b) (Col N k t) ℂ) (F U : Mask N) :=
  ∑ i, ∑ r, ∑ h : Hist k t, ∑ E, if hit F U i E then ‖V r (E,h)‖^2 else 0

theorem nSample_eq (F U : Mask N) (E : DB N) :
    Records.nSample ((U,F),E) = ∑ i, if hit F U i E then (1:ℝ) else 0 := by
  have he : (Records.active E).filter (fun i => thin F U i) =
      univ.filter (fun i => hit F U i E) := by
    ext i
    cases e : E i <;> simp [Records.active,thin,hit,e]
  simp [Records.nSample,recordCount,he]

theorem dropped_eq (V : Matrix (WorkRow d k b) (Col N k t) ℂ) (F U : Mask N) :
    dropped V F U = ∑ E, (∑ h, ∑ r, ‖V r (E,h)‖^2) * Records.nSample ((U,F),E) := by
  simp only [dropped, nSample_eq, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_mul]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_comm, sum_comm (s := (univ : Finset (DB N)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem dropped_sum (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (F U : Mask N) :
    (∑ z, dropped (Records.trajectoryBlock L D init P F z) F U) =
    ∑ E, (∑ h, ∑ r, ‖Records.trajectoryPrefix L D init P F r (E,h)‖^2) *
      Records.nSample ((U,F),E) := by
  simp only [dropped_eq]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_mul]
  congr 1
  rw [sum_eq_single (Records.outside (F,F) E)]
  · simp [Records.trajectoryBlock,restrictColumns]
  · intro z _ hz
    simp [Records.trajectoryBlock,restrictColumns,Ne.symm hz]
  · simp

end
end Collision.CubeRoot.Physical
