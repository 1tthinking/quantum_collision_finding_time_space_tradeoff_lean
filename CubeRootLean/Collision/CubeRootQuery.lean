module

public import Collision.Theorem11
public import Collision.DiagonalReadout
public import Collision.DiagonalStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The cube-root query lower bound for collision finding

For a uniform function from `Fin M` to `Fin N`, the centered diagonal
estimate bounds success for any space budget.
-/

@[expose] public section
namespace Collision

variable {M N S T : ℕ} [NeZero N]

/-- One or more query slots give success at most `2 T³ / N`. -/
theorem collision_query_cubic (hT : 1 ≤ T)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S) :
    (N : ℝ) * collisionSuccess A ≤ 2 * (T : ℝ) ^ 3 := by
  have he : √((N : ℝ) * collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  by_cases h : T = 1
  · subst T
    rw [A.circuit.diagonal_one A.init A.init_mass, add_zero] at he
    simpa using (Real.sqrt_le_iff.mp he).2
  have hc := A.circuit.diagonal_cubic A.init A.init_mass (by omega)
  apply (Real.sqrt_le_iff.mp (he.trans hc)).2.trans
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [show (0 : ℝ) ≤ (T : ℝ) ^ 3 by positivity]

/-- At any fixed positive success probability, queries alone cost Ω(N^(1/3)). -/
theorem collision_query_cube_root (hT : 1 ≤ T)
    (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    {p : ℝ} (hp : 0 < p) (hsuccess : p ≤ collisionSuccess A) :
    (p / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) := by
  rw [← Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    Real.rpow_ofNat]
  linarith only [collision_query_cubic hT A,
    mul_le_mul_of_nonneg_left hsuccess (Nat.cast_nonneg (α := ℝ) N)]

end Collision
