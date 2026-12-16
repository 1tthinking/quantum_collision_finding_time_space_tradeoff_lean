module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Address-only collision extraction (Lemma 2.1)

For each valid report, write the decompressed state as an array of amplitudes on the
reported cells. The other registers are absorbed in the coefficient space `E`. On the
ordinary label coordinates, compression subtracts the uniform component of each cell.
The recorded amplitude array is therefore `centeredPair`. We prove the sharp error
term `√(2/M)` directly, by orthogonally separating the row means from their residuals.
All projections use real scalars, so the proof applies also to complex Hilbert spaces
with their underlying real inner product.
-/

@[expose] public section

namespace Collision.Extraction

open scoped BigOperators RealInnerProductSpace

variable {Y R E : Type*} [Fintype Y] [Fintype R] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The uniform component along the ordinary labels of one cell. -/
noncomputable def mean (f : Y → E) : E := (Fintype.card Y : ℝ)⁻¹ • ∑ y, f y

/-- Compression on the ordinary value subspace, with `none` the blank basis state.
The blank collects the coefficient of the normalized uniform vector. -/
noncomputable def compressCell (f : Y → E) : Option Y → E
  | none => √(Fintype.card Y) • mean f
  | some y => f y - mean f

/-- Compression on the tensor product of the two reported cells. -/
noncomputable def compressPair (f : Y → Y → E) (a b : Option Y) : E :=
  compressCell (fun x => compressCell (f x) b) a

/-- The ordinary-label coefficients after compressing both cells. -/
noncomputable def centeredPair (f : Y → Y → E) (a b : Y) : E :=
  (f a b - mean (f a)) - mean (fun x => f x b - mean (f x))

@[simp] theorem compressPair_some (f : Y → Y → E) (a b : Y) :
    compressPair f (some a) (some b) = centeredPair f a b := rfl

/-- Squared norm of the branches corresponding to valid address reports. -/
noncomputable def totalMass (ψ : R → Y → Y → E) : ℝ :=
  ∑ r, ∑ a, ∑ b, ‖ψ r a b‖ ^ 2

/-- Probability of equality on the two reported cells in the decompressed state. -/
noncomputable def success (ψ : R → Y → Y → E) : ℝ := ∑ r, ∑ y, ‖ψ r y y‖ ^ 2

/-- Probability of a nonblank equality on the reported cells after compression. -/
noncomputable def recorded (ψ : R → Y → Y → E) : ℝ :=
  ∑ r, ∑ y, ‖compressPair (ψ r) (some y) (some y)‖ ^ 2

variable [Nonempty Y]

/-- Pythagoras for a label array split into its uniform and centered parts. -/
theorem split_mean (f : Y → E) :
    (∑ y, ‖f y - mean f‖ ^ 2) + Fintype.card Y * ‖mean f‖ ^ 2 = ∑ y, ‖f y‖ ^ 2 := by
  have hsum : (∑ y, f y) = (Fintype.card Y : ℝ) • mean f := by
    simp [mean, smul_smul, Fintype.card_ne_zero]
  have hcross : (∑ y, inner ℝ (f y) (mean f)) = Fintype.card Y * ‖mean f‖ ^ 2 := by
    rw [← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcross]
  ring

/-- Compressing one cell preserves the squared norm, including its blank component. -/
theorem compressCell_energy (f : Y → E) :
    (∑ y : Option Y, ‖compressCell f y‖ ^ 2) = ∑ y, ‖f y‖ ^ 2 := by
  rw [Fintype.sum_option]
  simp only [compressCell, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [add_comm] using split_mean f

/-- Energy of the uniform component of a cell. -/
theorem mean_energy_le (f : Y → E) :
    Fintype.card Y * ‖mean f‖ ^ 2 ≤ ∑ y, ‖f y‖ ^ 2 := by
  linarith [split_mean f, Finset.sum_nonneg (s := Finset.univ) (fun y _ => sq_nonneg ‖f y - mean f‖)]

private theorem norm_add_sq_le (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith

/-- Squared operator-norm estimate for the error on the equality diagonal. -/
theorem diagonal_error (f : Y → Y → E) :
    (∑ y, ‖f y y - centeredPair f y y‖ ^ 2) ≤
      (2 / Fintype.card Y) * ∑ a, ∑ b, ‖f a b‖ ^ 2 := by
  let m : ℝ := Fintype.card Y
  let row (a : Y) := mean (f a)
  let g (a b : Y) := f a b - row a
  let col (b : Y) := mean (fun a => g a b)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hrow : (∑ a, ∑ b, ‖g a b‖ ^ 2) + m * (∑ a, ‖row a‖ ^ 2) = ∑ a, ∑ b, ‖f a b‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => split_mean (f a))
  have hcol : m * (∑ b, ‖col b‖ ^ 2) ≤ ∑ a, ∑ b, ‖g a b‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_comm (f := fun a b => ‖g a b‖ ^ 2)]
    exact Finset.sum_le_sum (fun b _ => mean_energy_le (fun a => g a b))
  have herr : (∑ y, ‖f y y - centeredPair f y y‖ ^ 2) ≤
      2 * ((∑ y, ‖row y‖ ^ 2) + ∑ y, ‖col y‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have heq : f y y - centeredPair f y y = row y + col y := by
      change f y y - (f y y - row y - col y) = _
      abel
    rw [heq]
    exact norm_add_sq_le _ _
  change _ ≤ 2 / m * _
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith only [mul_le_mul_of_nonneg_left herr hm.le, hrow, hcol]

/-- Lemma 2.1, allowing subnormalized amplitudes and an arbitrary finite set of reports.
For a unit state `totalMass ψ ≤ 1`, so the additive error is at most `√(2/M)`. -/
theorem addressOnly (ψ : R → Y → Y → E) :
    √(success ψ) ≤ √(recorded ψ) + √((2 / Fintype.card Y) * totalMass ψ) := by
  let p : R × Y → E := fun i => ψ i.1 i.2 i.2
  let q : R × Y → E := fun i => centeredPair (ψ i.1) i.2 i.2
  have h := norm_le_norm_add_norm_sub' (WithLp.toLp 2 p : PiLp 2 (fun _ : R × Y => E))
    (WithLp.toLp 2 q)
  rw [← WithLp.toLp_sub] at h
  simp only [PiLp.norm_eq_of_L2, Pi.sub_apply, Fintype.sum_prod_type, p, q] at h
  refine h.trans (add_le_add_right (Real.sqrt_le_sqrt ?_) _)
  unfold totalMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ => diagonal_error (ψ r))

end Collision.Extraction
