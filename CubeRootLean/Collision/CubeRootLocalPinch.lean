module

public import Collision.CubeRootVariational
public import Collision.CubeRootPinching
import Mathlib.Tactic

/-! # Stability of the resolvent fit under a measurement

Restrict the optimizer to block diagonal matrices. The restricted score
only sees the diagonal blocks of both Gram matrices. Completing the
square bounds the change of fit by the drop in the optimal score.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators
noncomputable section

variable {I J : Type} [DecidableEq J] (g : I → J) {A Z : Matrix I I ℂ}

theorem fixed (A : Matrix I I ℂ) : pinch g (pinch g A) = pinch g A := by
  ext i j
  by_cases h : g i = g j <;> simp [pinch,h]

variable [Fintype I]

theorem pinch_left (hz : pinch g Z = Z) (A : Matrix I I ℂ) :
    pinch g (Z * A) = Z * pinch g A := by
  rw [← hz]
  ext i j
  simp only [pinch, Matrix.of_apply, Matrix.mul_apply]
  by_cases hij : g i = g j
  · rw [ite_eq_left hij]
    exact sum_congr rfl fun k _ => by by_cases h : g k = g j <;> simp [hij,h, Ne.symm]
  · rw [ite_eq_right hij]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : g k = g j <;> simp [hk, hij]

theorem pinch_right (hz : pinch g Z = Z) (A : Matrix I I ℂ) :
    pinch g (A * Z) = pinch g A * Z := by
  rw [← hz]
  ext i j
  simp only [pinch, Matrix.of_apply, Matrix.mul_apply]
  by_cases hij : g i = g j
  · rw [ite_eq_left hij]
    exact sum_congr rfl fun k _ => by by_cases h : g k = g j <;> simp [hij,h, Ne.symm]
  · rw [ite_eq_right hij]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : g k = g j <;> simp [hk, hij]

theorem pinch_action (Q P : Matrix I I ℂ) (s : ℝ) (hz : pinch g Z = Z) :
    pinch g (action Q P s Z) = action (pinch g Q) (pinch g P) s Z := by
  have h (A B : Matrix I I ℂ) :
      pinch g (s • A + B) = s • pinch g A + pinch g B := by
    ext i j
    by_cases he : g i = g j <;> simp [pinch,he]
  rw [action, action, h, pinch_right g hz, pinch_left g hz]

theorem pinch_pair (hz : pinch g Z = Z) (A : Matrix I I ℂ) :
    pairing Z A = pairing Z (pinch g A) := by
  rw [pairing, pairing, ← hz]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, pinch,
    Matrix.of_apply]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    by_cases h : g i = g k <;> simp [h]

theorem pinch_score (Q P : Matrix I I ℂ) (s : ℝ) (hz : pinch g Z = Z) :
    score Q P s Z = score (pinch g Q) (pinch g P) s Z := by
  rw [score, score, pinch_pair g hz, pair_symm _ Z, pinch_pair g hz (action _ _ _ _),
    pinch_action g Q P s hz, pair_symm Z (action _ _ _ _)]

variable [DecidableEq I] [Fintype J] {Q P : Matrix I I ℂ}
    (hq : Q.PosSemidef) (hp : P.PosSemidef)

def blockFit (s : ℝ) := pinch g (fit (pinch_pos g hq) (pinch_pos g hp) s)

theorem block_equation {s : ℝ} (hs : 0 < s) :
    action (pinch g Q) (pinch g P) s (blockFit g hq hp s) = pinch g P := by
  let W := fit (pinch_pos g hq) (pinch_pos g hp) s
  have eq : action (pinch g Q) (pinch g P) s W = pinch g P :=
    equation (pinch_pos g hq) (pinch_pos g hp) hs
  have h (A B : Matrix I I ℂ) :
      pinch g (s • A + B) = s • pinch g A + pinch g B := by
    ext i j
    by_cases he : g i = g j <;> simp [pinch,he]
  have hh := congrArg (pinch g) eq
  rw [action, h, pinch_left g (fixed g Q), pinch_right g (fixed g P), fixed] at hh
  exact hh

theorem block_score {s : ℝ} (hs : 0 < s) :
    score Q P s (blockFit g hq hp s) =
      (fit (pinch_pos g hq) (pinch_pos g hp) s * pinch g P).trace.re := by
  rw [pinch_score g Q P s (show pinch g (blockFit g hq hp s) = _ from fixed g _)]
  have eq := block_equation g hq hp hs
  have hv : score (pinch g Q) (pinch g P) s (blockFit g hq hp s) =
      (blockFit g hq hp s * pinch g P).trace.re := by
    rw [score, eq, pair_symm (pinch g P), pairing, (pinch_pos g hp).isHermitian.eq]
    ring
  apply le_antisymm (score_max (pinch_pos g hq) (pinch_pos g hp) hs _)
  rw [hv, ← score_fit (pinch_pos g hq) (pinch_pos g hp) hs, ← sub_nonneg,
    score_gap (pinch_pos g hq) (pinch_pos g hp) eq]
  exact add_nonneg (mul_nonneg hs.le (err_nonneg (pinch_pos g hq) _))
    (err_nonneg (pinch_pos g hp) _)

def gap (s : ℝ) := integrand hq hp s - integrand (pinch_pos g hq) (pinch_pos g hp) s

theorem pinch_error {s : ℝ} (hs : 0 < s) :
    err P (fit hq hp s - blockFit g hq hp s) ≤ s * gap g hq hp s := by
  have h := score_le hq hp hs (blockFit g hq hp s)
  rw [block_score g hq hp hs] at h
  rw [gap, integrand, integrand, pinch_trace, ← sub_div, mul_div_cancel₀ _ hs.ne']
  linarith only [h]

/-- The exact quantity charged to refitting after pinching. -/
theorem pinch_integral (hs : supported hq hp)
    (hs' : supported (pinch_pos g hq) (pinch_pos g hp)) :
    IntegrableOn (gap g hq hp) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi 0, gap g hq hp s) =
        relative hq hp - relative (pinch_pos g hq) (pinch_pos g hp) := by
  have h := integrand_integrable hq hp hs
  have h' := integrand_integrable _ _ hs'
  refine ⟨h.sub h',?_⟩
  unfold gap
  rw [integral_sub h h', relative_integral _ _ hs, relative_integral _ _ hs',
    pinch_trace, pinch_trace]
  ring

end
end Collision.CubeRoot.LocalFit
