module

public import Collision.CubeRootFitMap
public import Collision.CubeRootSampleTargets
public import Collision.CubeRootDecodedTarget
import Mathlib.Tactic

/-! # Record error after decoding

On each visible slice, the decoding contraction preserves the fit
bound on unsampled addresses. Sampled targets are paid for by their
recorded mass. Summing the slices gives the record charge.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix LocalFit Real
open scoped BigOperators Classical
noncomputable section

private theorem decode_error {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I K ℂ) (X Y : Matrix I J ℂ) (W : Matrix J K ℂ) (b : Bool)
    (hw : Contract W) (h : X * W = if b then 0 else A) :
    hs (A - Y * W) ≤ 2 * (hs (X - Y) + hs (if b then A else 0)) := by
  have he : A - Y * W = (X - Y) * W + (if b then A else 0) := by
    rw [Matrix.sub_mul, h]
    cases b <;> simp
    abel
  rw [he]
  exact (hs_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hw.hs_le _) _) (by norm_num))

variable {N d k t b : ℕ} [NeZero N]

theorem fitted_records (F U : Mask N) (L : Block N d k t) (D : Block N d k b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) (z : DB N) (c m : ℝ) :
    (𝔼 y, ∑ i, hs (slice F z (centered L D init P F y i) -
      slice F z (base L D init P) * fitted F U L D init P z c m y i)) ≤
      2 * ((ensemble F L D init P z).fitError c m U +
        dropped (Records.trajectoryBlock L D init P F z) F U) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_right (centered_dropped F U L D init P z) _) (by norm_num))
  rw [Reveal.fitError, Fintype.card_fin, ← expect_add_distrib, mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [fitted_eq]
  exact decode_error _ _ _ _ (U i) (leave_contract F U k t i y)
    (target_leave F U L D init P z y i)

theorem all_records (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (ε : ℝ) (T : ℕ) (F U : Mask N) :
    (∑ z, 𝔼 y, ∑ i, hs (slice F z (centered L D init P F y i) -
      slice F z (base L D init P) * fitted F U L D init P z (ε⁻¹^2) (ε^3*T) y i)) ≤
      2 * recordCharge L D init P ε T F U := by
  apply (sum_le_sum fun z _ => fitted_records F U L D init P z (ε⁻¹^2) (ε^3*T)).trans_eq
  rw [← Finset.mul_sum, sum_add_distrib, dropped_sum]
  rfl

end
end Collision.CubeRoot.Physical
