module

public import Collision.CubeRootAverage
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! # Applying the clipped scales to the averaged local multiplier

`A` indexes addresses, `V` labels, and `I` the work rows. Each observed
sample string specifies a column block. The estimates on one block
pass to the block diagonal multiplier without a factor for the number
of strings.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Real Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K A V Z : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype V]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (X : Matrix I J ℂ) (Y : A → V → Matrix I K ℂ) {c m : ℝ}

/-- A right multiplier for each address at the given label. -/
def clipped (c m : ℝ) (p : A → V → ℝ) (y : V) (i : A) : Matrix J K ℂ :=
  average X (Y i y) (clipScale c m p y i)

theorem clipped_zero {p : A → V → ℝ} {i : A} {y : V} (h : p i y = 0) :
    clipped X Y c m p y i = 0 := by
  rw [clipped, clipScale_zero c m y i h]
  apply norm_le_zero_iff.mp
  simpa only [mul_zero] using norm_average_le X (Y i y) (le_rfl : (0:ℝ) ≤ 0)

theorem clipped_caps (hc : 0 ≤ c) (hm : 0 ≤ m) (p : A → V → ℝ) (y : V) :
    SingleCap (clipped X Y c m p y) (3*c / Fintype.card V) ∧
      RightCap (clipped X Y c m p y) (3*c*m / Fintype.card V) := by
  constructor
  · intro i x
    have hb := clipScale_bounds c m p y i
    refine (average_cap X (Y i y) hb.1 x).trans
      (mul_le_mul_of_nonneg_right ?_ (by unfold mass; positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hb.1 hb.2.1 2).trans_eq (sq_sqrt (by positivity))) (by norm_num)
  · intro x
    apply (sum_le_sum fun i _ => average_cap X (Y i y) (clipScale_bounds c m p y i).1 x).trans
    rw [← sum_mul, ← mul_sum, mul_assoc 3 c m, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (clipScale_sq hc hm p y) (by norm_num))
      (by unfold mass; positivity)

theorem clipped_caps_scaled [Nonempty V] (hc : 0 ≤ c) (hm : 0 ≤ m)
    (p : A → V → ℝ) (y : V) :
    let R := fun i => √(Fintype.card V : ℝ) • clipped X Y c m p y i
    SingleCap R (3*c) ∧ RightCap R (3*c*m) := by
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨h1, h2⟩ := clipped_caps X Y hc hm p y
  have he (x : J → ℂ) (B : Matrix J K ℂ) :
      mass (x ᵥ* (√(Fintype.card V : ℝ) • B)) =
        Fintype.card V * mass (x ᵥ* B) := by
    simp only [Matrix.vecMul_smul, mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_sqrt hN.le, mul_sum]
  constructor
  · intro i x
    rw [he]
    apply (mul_le_mul_of_nonneg_left (h1 i x) hN.le).trans_eq
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne']
  · intro x
    simp_rw [he, ← mul_sum]
    apply (mul_le_mul_of_nonneg_left (h2 x) hN.le).trans_eq
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne']

/-- Equation (lip) for the concrete averaged multiplier. -/
theorem clipped_lip (c m : ℝ) (p p' : A → V → ℝ) (y : V) :
    ∑ i, ‖clipped X Y c m p y i - clipped X Y c m p' y i‖ ^ 2 ≤
      169 * ∑ i, (√(p i y) - √(p' i y))^2 := by
  simpa only [clipped, show (13:ℝ)^2 = 169 by norm_num] using
    clip_lip c m p p' y (fun i => average X (Y i y)) 13
      (fun i _ _ => norm_average_sub_le X (Y i y))

/-- The same estimate after acting on arbitrary restricted rows of `X`. -/
theorem clipped_hs_lip {H : Type} [Fintype H] (W : Matrix H J ℂ)
    (c m : ℝ) (p p' : A → V → ℝ) (y : V) :
    ∑ i, hs (W * clipped X Y c m p y i - W * clipped X Y c m p' y i) ≤
      (169 * ∑ i, (√(p i y) - √(p' i y))^2) * hs W := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (clipped_lip X Y c m p p' y)
    (by unfold hs mass; positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← Matrix.mul_sub, hs, hs, mul_sum]
  exact sum_le_sum fun a _ => vecMul_mass_le _ (W a)

/-- Clipping a good label leaves its fit unchanged. At a bad label the
new squared error is bounded by eight times the target mass. -/
theorem clipped_error [DecidableEq V] (hc : 0 ≤ c) (hm : 0 ≤ m)
    {p : A → V → ℝ} (hp : ∀ i y, 0 ≤ p i y) (i : A) (y : V)
    (he : hs (Y i y) = p i y * hs X) :
    hs (Y i y - X * clipped X Y c m p y i) ≤
      hs (Y i y - X * average X (Y i y) √(p i y)) +
        if y ∈ badLabels c m p i then 8 * hs (Y i y) else 0 := by
  split
  · have hb := clipScale_bounds c m p y i
    have hfit : hs (X * clipped X Y c m p y i) ≤ 3 * hs (Y i y) := by
      rw [he, ← mul_assoc, hs, hs, mul_sum]
      refine sum_le_sum fun a _ => (average_cap X (Y i y) hb.1 (X a)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hb.1 hb.2.2 2).trans_eq (sq_sqrt (hp i y))) (by norm_num))
        (by unfold mass; positivity)
    have hneg (W : Matrix I K ℂ) : hs (-W) = hs W := by
      simp only [hs, mass, Matrix.neg_apply, norm_neg]
    rw [sub_eq_add_neg]
    apply (hs_add_le _ _).trans
    rw [hneg]
    have ha : 0 ≤ hs (Y i y - X * average X (Y i y) √(p i y)) := by unfold hs mass; positivity
    linarith only [hfit, ha]
  · rename_i hy
    rw [clipped, clipScale_eq_of_notMem hc hm hp hy, add_zero]

theorem sum_clipped_error [DecidableEq V] (hc : 0 ≤ c) (hm : 0 ≤ m)
    {p : A → V → ℝ} (hp : ∀ i y, 0 ≤ p i y)
    (he : ∀ i y, hs (Y i y) = p i y * hs X) :
    ∑ i, ∑ y, hs (Y i y - X * clipped X Y c m p y i) ≤
      (∑ i, ∑ y, hs (Y i y - X * average X (Y i y) √(p i y))) +
        8 * ∑ i, ∑ y ∈ badLabels c m p i, hs (Y i y) := by
  apply (sum_le_sum fun i _ => sum_le_sum fun y _ =>
    clipped_error X Y hc hm hp i y (he i y)).trans_eq
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, mul_sum]

section Blocks
variable [Fintype Z] [DecidableEq Z]
omit [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Put the column blocks of the observed sample into one matrix. -/
def sampleColumns (W : Z → Matrix I J ℂ) : Matrix I (J × Z) ℂ :=
  Matrix.of fun i j => W j.2 i j.1

omit [DecidableEq Z] in
theorem hs_sampleColumns (W : Z → Matrix I J ℂ) :
    hs (sampleColumns W) = ∑ z, hs (W z) := by
  simp only [hs, mass, Fintype.sum_prod_type, sampleColumns, Matrix.of_apply]
  rw [sum_comm (s := (univ : Finset Z))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [Fintype K] in
theorem sampleColumns_mul (W : Z → Matrix I J ℂ) (R : Z → Matrix J K ℂ) :
    sampleColumns W * blockDiagonal R = sampleColumns (fun z => W z * R z) := by
  ext i ⟨k,z⟩
  simp [sampleColumns, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, mul_ite]

theorem hs_sampleColumns_sub (W : Z → Matrix I J ℂ) (D : Z → Matrix I K ℂ)
    (R : Z → Matrix J K ℂ) :
    hs (sampleColumns D - sampleColumns W * blockDiagonal R) =
      ∑ z, hs (D z - W z * R z) := by
  rw [sampleColumns_mul]
  exact hs_sampleColumns (fun z => D z - W z * R z)

private theorem vecMul_block (R : Z → Matrix J K ℂ) (x : J × Z → ℂ) :
    mass (x ᵥ* blockDiagonal R) =
      ∑ z, mass ((fun j => x (j,z)) ᵥ* R z) := by
  simp only [mass, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, mul_ite]

/-- Joint and individual caps pass to the diagonal assembly over samples. -/
theorem block_caps (R : Z → A → Matrix J K ℂ) {a b : ℝ}
    (h : ∀ z, SingleCap (R z) a ∧ RightCap (R z) b) :
    SingleCap (fun i => blockDiagonal fun z => R z i) a ∧
      RightCap (fun i => blockDiagonal fun z => R z i) b := by
  have he (x : J × Z → ℂ) : mass x = ∑ z, mass (fun j => x (j,z)) := by
    simp only [mass, Fintype.sum_prod_type]
    exact sum_comm
  constructor
  · intro i x
    rw [vecMul_block, he x, mul_sum]
    exact sum_le_sum fun z _ => (h z).1 i _
  · intro x
    simp_rw [vecMul_block, he x, mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun z _ => (h z).2 _

end Blocks

end
end Collision.CubeRoot.LocalFit
