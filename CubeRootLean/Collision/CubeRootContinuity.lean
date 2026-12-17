module

public import Collision.CubeRootSylvester
import Mathlib.Tactic

/-! # Continuity of the local fits for positive parameters

The spectral kernel may have a zero denominator. Such entries vanish
identically as functions of the parameter, even for singular Gram matrices.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef)

theorem continuousOn_kernel : ContinuousOn (kernel hq hp) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j => ?_
  change Continuous (fun s : Set.Ioi (0 : ℝ) =>
    overlap hq hp i j / (↑(s.val * eigen hq i + eigen hp j) : ℂ))
  by_cases he : eigen hq i = 0 ∧ eigen hp j = 0
  · simp only [he.1, he.2, mul_zero, add_zero, Complex.ofReal_zero, div_zero]
    exact continuous_const
  refine continuous_const.div (by fun_prop) fun s => Complex.ofReal_ne_zero.mpr ?_
  have h0 : 0 < s.val := s.property
  have hi : 0 ≤ eigen hq i := hq.eigenvalues_nonneg i
  have hj : 0 ≤ eigen hp j := hp.eigenvalues_nonneg j
  exact ne_of_gt (by
    rcases hi.eq_or_lt with e | e
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le hi)
        (lt_of_le_of_ne hj (fun h => he ⟨e.symm, h.symm⟩))
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 e) hj)

theorem continuousOn_solve : ContinuousOn (solve hq hp) (Set.Ioi 0) := by
  have hk := continuousOn_kernel hq hp
  rw [continuousOn_iff_continuous_domRestrict] at hk ⊢
  exact (continuous_const.matrix_mul hk).matrix_mul continuous_const

theorem continuousOn_fit : ContinuousOn (fit hq hp) (Set.Ioi 0) := by
  have hw := continuousOn_solve hq hp
  rw [continuousOn_iff_continuous_domRestrict] at hw ⊢
  exact hw.matrix_mul continuous_const

end
end Collision.CubeRoot.LocalFit
