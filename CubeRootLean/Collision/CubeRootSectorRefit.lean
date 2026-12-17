module

public import Collision.CubeRootClassicalSector
public import Collision.CubeRootRecordTag
import Mathlib.Tactic

/-! # Fitting separately in each query sector

The pinched Sylvester solution solves the equation on each restricted
sector. Solutions have a unique action on the output columns even for
singular Gram matrices. Averaging therefore gives exactly the separate
fits, with squared error charged to the information lost by pinching.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I J K B V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype B]
  [Fintype V] [DecidableEq I] [DecidableEq B] [DecidableEq J] [DecidableEq K]

omit [Fintype B] [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I]
  [Fintype K] in
theorem rowsOf_mul (X : Matrix I J ℂ) (Z : Matrix J K ℂ) (g : I → B) (d : B) :
    rowsOf (X * Z) g d = rowsOf X g d * Z := by
  ext i k
  by_cases h : g i = d <;> simp [rowsOf, Matrix.mul_apply, h]

omit [Fintype B] [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem rowsOf_fixed_mul {Z : Matrix I I ℂ} (Y : Matrix I J ℂ)
    (g : I → B) (d : B) (hz : pinch g Z = Z) :
    rowsOf (Z * Y) g d = Z * rowsOf Y g d := by
  rw [← hz]
  ext i j
  simp only [rowsOf, Matrix.of_apply, Matrix.mul_apply, pinch]
  by_cases hi : g i = d
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : g k = d <;> simp [hi, hk, Ne.symm]
  · rw [ite_eq_right hi]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : g k = d <;> simp [hi, hk]

omit [Fintype B] [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem rowsOf_gram (X : Matrix I J ℂ) (g : I → B) (d : B) :
    gram (rowsOf X g d) = rowsOf (pinch g (gram X)) g d := by
  ext i k
  by_cases hi : g i = d <;> by_cases hk : g k = d <;>
    simp [rowsOf, gram, pinch, Matrix.mul_apply, conjTranspose_apply, hi, hk, Ne.symm]

omit [DecidableEq I] [DecidableEq K] in
private theorem zero_of_hs (Z : Matrix I K ℂ) (h : hs Z = 0) : Z = 0 := by
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => Resolvent.mass_nonneg (Z i))).mp h i
    (mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖Z i j‖)).mp hi j (mem_univ j)))

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem solution_output_unique (X : Matrix I J ℂ) (Y : Matrix I K ℂ)
    {s : ℝ} (hs' : 0 < s) {Z W : Matrix I I ℂ}
    (hz : action (gram X) (gram Y) s Z = gram Y)
    (hw : action (gram X) (gram Y) s W = gram Y) :
    Z * Y = W * Y := by
  have he : action (gram X) (gram Y) s (Z - W) = 0 := by
    rw [← sub_self (gram Y)]
    calc
      _ = action (gram X) (gram Y) s Z - action (gram X) (gram Y) s W := by
        simp only [action, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
        abel
      _ = _ := by rw [hz, hw]
  have hh := pair_energy (gram X) (gram Y) s (Z - W)
  rw [he, pairing, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, err_gram Y] at hh
  have h0 : hs ((Z-W) * Y) = 0 :=
    le_antisymm ((le_add_of_nonneg_left (mul_nonneg hs'.le
      (err_nonneg (gram_pos X) _))).trans_eq hh.symm) (by unfold hs mass; positivity)
  exact sub_eq_zero.mp (by rw [← Matrix.sub_mul]; exact zero_of_hs _ h0)

variable (X : Matrix I J ℂ) (Y : Matrix I K ℂ) (g : I → B)

omit [DecidableEq J] [DecidableEq K] in
theorem blockFit_restricted (d : B) {s : ℝ} (hs' : 0 < s) :
    blockFit g (gram_pos X) (gram_pos Y) s * rowsOf Y g d =
      fit (gram_pos (rowsOf X g d)) (gram_pos (rowsOf Y g d)) s * rowsOf Y g d := by
  let Z := blockFit g (gram_pos X) (gram_pos Y) s
  have hz : pinch g Z = Z := fixed g _
  apply solution_output_unique (rowsOf X g d) (rowsOf Y g d) hs' _
    (equation _ _ hs')
  have he : action (pinch g (gram X)) (pinch g (gram Y)) s Z = pinch g (gram Y) :=
    block_equation g (gram_pos X) (gram_pos Y) hs'
  have hlin (A B : Matrix I I ℂ) :
      rowsOf (s • A + B) g d = s • rowsOf A g d + rowsOf B g d := by
    ext i k
    by_cases hi : g i = d <;> simp [rowsOf, hi]
  have hh := congrArg (fun A => rowsOf A g d) he
  dsimp only [action] at hh
  rw [hlin, rowsOf_mul, rowsOf_fixed_mul _ g d hz] at hh
  rw [action, rowsOf_gram, rowsOf_gram]
  exact hh

omit [DecidableEq J] in
theorem sectorMap_refit (d : B) {u : ℝ} (hu : 0 < u) :
    rowsOf (sectorMap g (gram_pos X) (gram_pos Y) u * Y) g d =
      rowsOf X g d * average (rowsOf X g d) (rowsOf Y g d) u := by
  rw [rowsOf_fixed_mul _ g d (sectorMap_fixed g _ _ hu),
    sectorMap_mul _ _ _ _ hu, averageOutput, mul_average _ _ hu]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ha
  have ha' : 0 < a := zero_lt_one.trans_le ha.1
  dsimp only
  rw [produced, multiplier_output _ _ ha' hu, blockFit_restricted X Y g d (by positivity)]

theorem refit_one {u : ℝ} (hu : 0 ≤ u) (hr : ∃ R, Y = X * R) :
    (∑ d, hs (rowsOf (X * average X Y u) g d -
      rowsOf X g d * average (rowsOf X g d) (rowsOf Y g d) u)) ≤
      8 * drop g (gram_pos X) (gram_pos Y) := by
  rcases hu.eq_or_lt with hz | hu
  · subst u
    have he (P : Matrix I J ℂ) (Q : Matrix I K ℂ) : average P Q 0 = 0 :=
      norm_le_zero_iff.mp (by simpa using norm_average_le P Q (le_refl (0:ℝ)))
    apply le_trans _ (average_pinch X Y g zero_lt_one hr)
    simp only [he, Matrix.mul_zero, sub_zero]
    have hzero : rowsOf (0 : Matrix I K ℂ) g = 0 := by
      funext d
      ext i j
      simp [rowsOf]
    rw [hzero]
    simp only [Pi.zero_apply, hs, mass, Matrix.zero_apply, norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0), sum_const_zero]
    positivity
  · have he (A Q : Matrix I K ℂ) (d : B) :
        rowsOf A g d - rowsOf Q g d = rowsOf (A-Q) g d := by
      ext i j
      by_cases h : g i = d <;> simp [rowsOf, h]
    simp_rw [← sectorMap_refit X Y g _ hu, he]
    rw [hs_rows_sum]
    exact average_pinch X Y g hu hr

theorem refit_bound (X : Matrix I J ℂ) (Y : Option V → Matrix I K ℂ)
    (g : I → B) (u : V → ℝ) (hu : ∀ y, 0 ≤ u y)
    (hsum : ∑ y, gram (Y y) = gram X) :
    (∑ y : V, ∑ d, hs (rowsOf (X * average X (Y (some y)) (u y)) g d -
      rowsOf X g d * average (rowsOf X g d) (rowsOf (Y (some y)) g d) (u y))) ≤
      8 * recordLoss g X Y := by
  let v : Option V → ℝ := fun o => o.elim 0 u
  have hv : ∀ o, 0 ≤ v o := by rintro (_|y); exact le_rfl; exact hu y
  rw [recordLoss, ← relative_pinch_sum (gram_pos X) (fun y => gram_pos (Y y)) hsum g,
    Finset.mul_sum]
  apply le_trans _ (sum_le_sum fun y _ => refit_one X (Y y) g (hv y)
    (right_of_gram_sum X Y hsum y))
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (by unfold hs mass; positivity)

end
end Collision.CubeRoot.LocalFit
