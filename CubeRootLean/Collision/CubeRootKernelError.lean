module

public import Collision.CubeRootInterpolation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Error of the weighted feature from a skew recurrence

A skew sequence has orthogonal adjacent terms. Its norms are log-convex
by Cauchy–Schwarz, allowing interpolation between the initial error and
one bound at a higher order.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {M δ : ℝ} (v : ℕ → E)
  (hskew : ∀ i j, ⟪v (i+1), v j⟫ = -⟪v i, v (j+1)⟫)

include hskew

theorem skew_log_convex (j : ℕ) :
    ‖v (j+1)‖^2 ≤ ‖v j‖ * ‖v (j+2)‖ := by
  rw [← real_inner_self_eq_norm_sq, hskew]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

theorem skew_orthogonal (j : ℕ) : ⟪v j, v (j+1)⟫ = 0 := by
  have h := hskew j j
  rw [real_inner_comm (v j) (v (j+1))] at h
  linarith only [h]

theorem skew_norm_sq (j : ℕ) :
    ‖v j - (2:ℝ) • v (j+1)‖^2 = ‖v j‖^2 + 4 * ‖v (j+1)‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, skew_orthogonal v hskew,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- An order-k norm estimate bounds the squared weighted error. -/
theorem skew_interpolation (hk : 0 < k) (hd : 0 < δ)
    (hu : ‖v k‖ ≤ (2*(k:ℝ))^k * M) (hM : M ≤ exp (k:ℝ) * δ) :
    ‖v 0 - (2:ℝ) • v 1‖^2 ≤
      (1 + 16*((k:ℝ)*exp 1)^2) * (‖v 0‖^2 + δ^2) := by
  rw [skew_norm_sq v hskew 0]
  exact interpolation_weighted_sq (fun j => ‖v j‖) hk hd
    (fun _ => norm_nonneg _) (skew_log_convex v hskew) hu hM

/-- With growth estimates at all positive orders one can choose the
order logarithmically in the ratio of the growth constant to the tolerance. -/
theorem skew_interpolation_log (hd : 0 < δ)
    (hu : ∀ j : ℕ, 0 < j → ‖v j‖ ≤ (2*(j:ℝ))^j * M) :
    ‖v 0 - (2:ℝ) • v 1‖^2 ≤
      (1 + 16*((1 + log (max (M/δ) 1))*exp 1)^2) * (‖v 0‖^2 + δ^2) := by
  obtain ⟨hk,hM,hk'⟩ := interpolationOrder_bounds M hd
  apply (skew_interpolation v hskew hk hd (hu _ hk) hM).trans
  gcongr

end
end Collision.CubeRoot.Kernel
