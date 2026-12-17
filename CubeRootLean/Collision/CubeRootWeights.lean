module

public import Collision.CubeRootRank
import Collision.DiagonalBlock
import Mathlib.Tactic

/-! # Weights of a tagged trajectory

The input and output each receive one third of the squared mass budget.
The prequery rows share the remaining third equally among query slots.
For an empty interval these rows are absent. Kraus operations may lose mass.
-/

@[expose] public section
namespace Collision.Circuit
open Finset Real
open scoped BigOperators
noncomputable section

variable {X Y Q B J : Type} {b n : ℕ}

/-- Keep the total length `b` fixed when looking back through a shorter tape. -/
def tapeScale (b : ℕ) : {n : ℕ} → TapeRow Y Q B n → ℝ
  | 0, _ => (√3)⁻¹
  | _+1, .inl j => tapeScale b j
  | _+1, .inr _ => (√(3*(b:ℝ)))⁻¹

def trajectoryScale (b : ℕ) : TrajectoryRow Y Q B b → ℝ :=
  Sum.elim (tapeScale b) (fun _ => (√3)⁻¹)

/-- Fixed linear map on the rows, independent of the table and input. -/
def trajectoryWeights (Y Q B : Type) (b : ℕ) :
    (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (TrajectoryRow Y Q B b → ℂ) where
  toFun v i := trajectoryScale b i • v i
  map_add' v w := by funext i; simp [smul_add]
  map_smul' a v := by funext i; simp [Complex.real_smul]; ring

variable [Fintype Q] [Fintype B] [Fintype Y] [DecidableEq Y]

private theorem tape_bound (D : Circuit X Y Q B n) (v : Q → ℂ) (H : X → Y) (b : ℕ) :
    (∑ i, (tapeScale b i)^2 * ‖D.tape v H i‖^2) ≤
      ((3:ℝ)⁻¹ + n*(3*(b:ℝ))⁻¹) * mass v := by
  induction D with
  | start =>
    change (∑ q : Q, ((√3)⁻¹)^2 * ‖v q‖^2) ≤ _
    simp [inv_pow, sq_sqrt, ← mul_sum, mass]
  | @step k D O K ih =>
    change (∑ i : TapeRow Y Q B k ⊕ (Outcomes B k × Q × Option Y),
      (tapeScale (n := k+1) b i)^2 * ‖(D.step O K).tape v H i‖^2) ≤ _
    rw [Fintype.sum_sum_type]
    have he : (∑ x : Outcomes B k × Q × Option Y,
        (tapeScale (n := k+1) b (.inr x))^2 *
         ‖(D.step O K).tape v H (.inr x)‖^2) =
        (3*(b:ℝ))⁻¹ * ∑ e, mass (D.runSegment v H e) := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_prod_type, mass, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_eq_single ((O.address q).map H)]
      · simp only [tapeScale, tape, ite_true, inv_pow, sq_sqrt (by positivity : 0 ≤ 3*(b:ℝ))]
      · intro y _ hy
        simp [tape, Ne.symm hy]
      · simp
    rw [he]
    simp only [tapeScale, tape, Nat.cast_succ]
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (D.diagSegment_mass H v)
      (by positivity : 0 ≤ (3*(b:ℝ))⁻¹))).trans_eq
    ring

/-- Scaling the endpoints and all recorded prequery rows is contractive
on the trajectory of an actual circuit, even with no queries. -/
theorem weighted_mass (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    mass (trajectoryWeights Y Q B b (D.trajectory v H)) ≤ mass v := by
  have ht := tape_bound D v H b
  have hh : (b:ℝ)*(3*(b:ℝ))⁻¹ ≤ (3:ℝ)⁻¹ := by
    by_cases h : b = 0
    · simp [h]
    · have : (0:ℝ) < b := by positivity
      exact le_of_eq (by field_simp)
  have hfin := mul_le_mul_of_nonneg_left (D.diagSegment_mass H v) (by norm_num : (0:ℝ) ≤ 3⁻¹)
  have hv : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
  have he : mass (trajectoryWeights Y Q B b (D.trajectory v H)) =
      (∑ i, (tapeScale b i)^2 * ‖D.tape v H i‖^2) +
      (3:ℝ)⁻¹ * ∑ e, mass (D.runSegment v H e) := by
    simp only [mass, trajectoryWeights, LinearMap.coe_mk, AddHom.coe_mk, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, Fintype.sum_sum_type, trajectoryScale,
      trajectory, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, inv_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 3), mul_sum]
  rw [he]
  linarith only [ht, hfin, mul_le_mul_of_nonneg_right hh hv]

variable [Fintype J]

/-- A different table and input may be used in each column. -/
theorem weighted_trace_le (D : Circuit X Y Q B b) (v : J → Q → ℂ) (H : J → X → Y) :
    let A := D.trajectoryMatrix v H (trajectoryWeights Y Q B b)
    (A * A.conjTranspose).trace.re ≤ ∑ j, mass (v j) := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [sum_comm]
  exact sum_le_sum fun j _ => D.weighted_mass (v j) (H j)

/-- The weighted work state is subnormalized at every fixed oracle. -/
theorem weighted_trace (D : Circuit X Y Q B b) (v : J → Q → ℂ)
    (hv : ∑ j, mass (v j) ≤ 1) (H : X → Y) :
    let A := D.trajectoryMatrix v (fun _ => H) (trajectoryWeights Y Q B b)
    (A * A.conjTranspose).trace.re ≤ 1 :=
  (D.weighted_trace_le v (fun _ => H)).trans hv

end
end Collision.Circuit
