module

public import Collision.HiddenBound
public import Collision.HiddenReadout
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Sharp potential drift on a physical hidden cell

The uncompressed input to a physical query has zero blank amplitude. On this
subspace the diagonal potential changes by at most twice the root mean square
of the log-trace increments times the mass of the cell. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Function Matrix Finset PartialCompression QueryBound Extraction
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Classical
noncomputable section

variable {Y E : Type*} [Fintype Y] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting half the mean mass makes the centered energy difference
have root mean square at most the mean mass. This is the scalar version
of bounding the diameter of the rank-two operator in (H2). -/
private theorem centeredDeviation (g : Y → E) :
    let n : ℝ := Fintype.card Y
    let M := ∑ y, ‖g y‖ ^ 2
    n * (∑ y, (‖g y - mean g‖ ^ 2 - ‖g y‖ ^ 2 + M / (2*n)) ^ 2) ≤ M ^ 2 := by
  intro n M
  let A := ∑ y, ‖g y - mean g‖ ^ 2
  let B := n * ‖mean g‖ ^ 2
  let I := fun y => inner ℝ (g y - mean g) (mean g)
  let r := M / (2*n) - ‖mean g‖ ^ 2
  have hab : A + B = M := split_mean g
  have hpos : 0 < n := by dsimp [n]; positivity
  have hr : n * r = (A-B)/2 := by
    dsimp [r]
    rw [mul_sub, ← hab, show n * ‖mean g‖ ^ 2 = B from rfl]
    field_simp
    ring
  have hsum : ∑ y, I y = 0 := by
    have hc : (∑ y, (g y - mean g)) = 0 := by
      simp [mean, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        Fintype.card_ne_zero]
    simp only [I, ← sum_inner, hc, inner_zero_left]
  have hsq : n * (∑ y, I y ^ 2) ≤ A * B := by
    have h : (∑ y, I y ^ 2) ≤ ∑ y, ‖g y - mean g‖ ^ 2 * ‖mean g‖ ^ 2 := by
      refine sum_le_sum fun y _ => ?_
      rw [← mul_pow, ← sq_abs (I y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _
    rw [← Finset.sum_mul] at h
    exact (mul_le_mul_of_nonneg_left h hpos.le).trans_eq (by dsimp [A, B]; ring)
  have heq (y : Y) :
      (‖g y - mean g‖ ^ 2 - ‖g y‖ ^ 2 + M / (2*n)) ^ 2 =
      r ^ 2 - (4*r) * I y + 4 * I y ^ 2 := by
    have hg := norm_add_sq_real (g y - mean g) (mean g)
    rw [sub_add_cancel] at hg
    rw [hg]
    dsimp [r, I]
    ring
  simp only [heq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
    sub_zero, sum_const, card_univ, nsmul_eq_mul]
  change n * (n * r ^ 2 + 4 * ∑ y, I y ^ 2) ≤ M ^ 2
  calc
    _ = (n * r) ^ 2 + 4 * (n * ∑ y, I y ^ 2) := by ring
    _ ≤ ((A-B)/2)^2 + 4 * (A*B) := by rw [hr]; gcongr
    _ ≤ M ^ 2 := by rw [← hab]; nlinarith [sq_nonneg (A-B)]

private theorem physicalDeviation (h : Y → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hh : ∑ y, h y ^ 2 ≤ Fintype.card Y * u ^ 2) (f : Cell Y E) (hf : f none = 0) :
    |potential h (comp f) - potential h f +
      (∑ y, h y) * (‖f‖ ^ 2 / (2 * Fintype.card Y))| ≤ u * ‖f‖ ^ 2 := by
  let g := fun y => f (some y)
  let M := ‖f‖ ^ 2
  let v := fun y => ‖g y - mean g‖ ^ 2 - ‖g y‖ ^ 2 + M / (2 * Fintype.card Y)
  have hm : (∑ y, ‖g y‖ ^ 2) = M := by
    simp only [M, PiLp.norm_sq_eq_of_L2, Fintype.sum_option, hf, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, g]
  have hv : (Fintype.card Y : ℝ) * (∑ y, v y ^ 2) ≤ M ^ 2 := by
    simpa only [v, hm] using centeredDeviation g
  have hd : |∑ y, h y * v y| ≤ u * M := by
    apply le_of_sq_le_sq _ (by dsimp [M]; positivity)
    rw [sq_abs]
    calc _ ≤ (∑ y, h y ^ 2) * ∑ y, v y ^ 2 := sum_mul_sq_le_sq_mul_sq univ h v
         _ ≤ (Fintype.card Y * u ^ 2) * ∑ y, v y ^ 2 :=
           mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ => sq_nonneg _)
         _ = u ^ 2 * (Fintype.card Y * ∑ y, v y ^ 2) := by ring
         _ ≤ u ^ 2 * M ^ 2 := by gcongr
         _ = _ := by ring
  simpa only [potential, QueryBound.comp, PiLp.toLp_apply, hf, smul_zero, add_zero,
    v, M, g, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul] using hd

/-- The sharp compressed-query drift on physical input states. -/
theorem sharpQueryDrift (h : Y → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hh : ∑ y, h y ^ 2 ≤ Fintype.card Y * u ^ 2)
    (V : Option Y → E → E) (hV : ∀ y w, ‖V y w‖ = ‖w‖)
    (f : Cell Y E) (hf : comp f none = 0) :
    potential h (query V f) ≤ potential h f + 2 * u * ‖f‖ ^ 2 := by
  let g := controlled V (comp f)
  have hblank : g none = 0 := by
    apply norm_eq_zero.mp
    change ‖V none (comp f none)‖ = 0
    rw [hV, hf, norm_zero]
  have hg : ‖g‖ = ‖f‖ := by
    calc ‖g‖ = ‖comp f‖ := by simp only [g, PiLp.norm_eq_of_L2, controlled, hV]
         _ = ‖f‖ := norm_comp _
  have hp : potential h g = potential h (comp f) := by
    simp only [potential, g, controlled, PiLp.toLp_apply, hV]
  have hlo := (abs_le.mp (physicalDeviation h hu hh (comp f) hf)).1
  have hhi := (abs_le.mp (physicalDeviation h hu hh g hblank)).2
  rw [comp_twice, norm_comp] at hlo
  rw [hg, hp] at hhi
  change potential h (comp g) ≤ _
  linarith

end
end Collision.HiddenDatabase
