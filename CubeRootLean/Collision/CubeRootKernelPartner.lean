module

public import Collision.CubeRootKernelShift
public import Collision.CubeRootPartnerCompare
public import Collision.CubeRootEnsembleRelative
import Mathlib.Tactic

/-! # Comparing a partner change and its pinched version

Apply the two pinching comparisons with the same midpoint, then use the
square-root identity separately in each real feature coordinate. The
two relative entropy drops add up to twice the loss of coin information.
This gives the comparison before shifting the spectral ratios.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B β : Type} [Fintype I] [Fintype B] [Fintype β]
  {A M C U a m c V : Matrix I I ℂ}

private theorem hs_slice_sum (X Y : Matrix (β × I) I ℂ) (Z : Matrix I I ℂ) :
    (∑ b, hs ((X.submatrix (fun i => (b,i)) id - Y.submatrix (fun i => (b,i)) id) * Z)) =
      hs ((X-Y)*Z) := by
  unfold hs
  rw [Fintype.sum_prod_type]
  rfl

/-- Sum the elementary comparison over a common feature basis. -/
theorem partner_slices (hU : PartnerRoots A M C U) (hV : PartnerRoots a m c V)
    (DA DM DR LA LM LR : Matrix (β × I) I ℂ)
    (hA : ∀ b, DA.submatrix (fun i => (b,i)) id * A =
      a * (LA.submatrix (fun i => (b,i)) id)ᴴ)
    (hM : ∀ b, DM.submatrix (fun i => (b,i)) id * M =
      m * (LM.submatrix (fun i => (b,i)) id)ᴴ) :
    (∑ b, hs (V * DR.submatrix (fun i => (b,i)) id * C -
      DM.submatrix (fun i => (b,i)) id * U * C)) +
    (∑ b, hs (LM.submatrix (fun i => (b,i)) id * V * c -
      U * LR.submatrix (fun i => (b,i)) id * c)) ≤
      16 * (hs ((DA-DM)*A) + hs ((LA-LM)*a)) +
      18 * (hs ((DR-DM)*C) + hs ((LR-LM)*c)) := by
  have h := sum_le_sum (s := univ) fun b _ => partner_compare hU hV
    (DR.submatrix (fun i => (b,i)) id) (LR.submatrix (fun i => (b,i)) id) (hA b) (hM b)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
    hs_slice_sum, hs_slice_sum, hs_slice_sum, hs_slice_sum] at h
  exact h

variable [DecidableEq I] [DecidableEq B] {R P Q : Matrix I I ℂ} (s : I → B)

omit [DecidableEq I] [Fintype I] in
theorem coinMiddle_pd (hP : P.PosDef) (hQ : Q.PosDef) :
    (coinMiddle P Q).PosDef := by
  have he : coinMiddle P Q = (2:ℝ)⁻¹ • (P + Q) := by
    rw [← coinMiddle_twice, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  exact (hP.add hQ).smul (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)

omit [Fintype B] [Fintype I] [DecidableEq I] in
theorem pinch_coinMiddle (P Q : Matrix I I ℂ) :
    pinch s (coinMiddle P Q) = coinMiddle (pinch s P) (pinch s Q) := by
  simp only [coinMiddle, pinch_expect, apply_ite (pinch s)]

def rootChange (P Q : Matrix I I ℂ) := midpointChange Q (CFC.sqrt (coinMiddle P Q))⁻¹

theorem rootChange_roots (hP : P.PosDef) (hQ : Q.PosDef) :
    PartnerRoots (CFC.sqrt Q) (CFC.sqrt (coinMiddle P Q)) (CFC.sqrt P) (rootChange P Q) := by
  let S := CFC.sqrt (coinMiddle P Q)
  have hM := coinMiddle_pd hP hQ
  have hu : IsUnit S := by
    rw [← isUnit_mul_self_iff]
    rw [show S*S = coinMiddle P Q from CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
    exact hM.isUnit
  have hS : S.PosDef := (CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.mpr hu
  have hd := S.isUnit_iff_isUnit_det.mp hu
  have hr : S*S⁻¹ = 1 := S.mul_nonsing_inv hd
  have hl : S⁻¹*S = 1 := S.nonsing_inv_mul hd
  exact partner_roots hP.posSemidef hQ.posSemidef hS.inv.isHermitian.eq (hr.trans hl.symm)
    (by change S * S⁻¹ * S = S; rw [hr, Matrix.one_mul])

private theorem root_factor (hp : P.PosSemidef) : CFC.sqrt P * (CFC.sqrt P)ᴴ = P := by
  rw [show (CFC.sqrt P)ᴴ = CFC.sqrt P from (CFC.sqrt_nonneg _).isSelfAdjoint,
    CFC.sqrt_mul_sqrt_self _ hp.nonneg]

private theorem assemble_bounds {a b c d z : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hbd : b ≤ d) (he : d + c = 2*z) :
    16*a + 18*b ≤ 36*z := by linarith

variable (hR : R.PosDef) (hA : A.PosDef)
  {v w z : I × I → β → ℝ}
  (hv : ∀ i j, pair (v i) (v j) = K (specRatio s hR i) (specRatio s hR j))
  (hw : ∀ i j, pair (w i) (w j) = K (specRatio s hA i) (specRatio s hA j))
  (hz : ∀ i j, pair (z i) (z j) =
    K (specRatio s (coinMiddle_pd hR hA) i) (specRatio s (coinMiddle_pd hR hA) j))
  (hvz : ∀ i j, pair (v i) (z j) = K (specRatio s hR i) (specRatio s (coinMiddle_pd hR hA) j))
  (hwz : ∀ i j, pair (w i) (z j) = K (specRatio s hA i) (specRatio s (coinMiddle_pd hR hA) j))

include hv hw hz hvz hwz

/-- The two differences before the spectral shifts are controlled by
the same loss. Only the two mixed Grams with the midpoint are needed. -/
theorem partner_comparison
    (hU : PartnerRoots (CFC.sqrt A) (CFC.sqrt (coinMiddle R A)) (CFC.sqrt R) U)
    (hV : PartnerRoots (CFC.sqrt (pinch s A)) (CFC.sqrt (pinch s (coinMiddle R A)))
      (CFC.sqrt (pinch s R)) V) :
    let C := CFC.sqrt R
    let c := CFC.sqrt (pinch s R)
    let DR := Dmap s hR v
    let DM := Dmap s (coinMiddle_pd hR hA) z
    let LR := Lmap s hR v
    let LM := Lmap s (coinMiddle_pd hR hA) z
    (∑ b, hs (V * DR.submatrix (fun i => (b,i)) id * C -
      DM.submatrix (fun i => (b,i)) id * U * C)) +
    (∑ b, hs (LM.submatrix (fun i => (b,i)) id * V * c -
      U * LR.submatrix (fun i => (b,i)) id * c)) ≤
      36 * coinLoss s R A := by
  intro C c DR DM LR LM
  have hM := coinMiddle_pd hR hA
  have ha := pinching_norm s hM hA _ _ (root_factor hA.posSemidef)
    (root_factor (pinch_pos s hA.posSemidef)) hw hz hwz
  have hr := pinching_norm s hM hR _ _ (root_factor hR.posSemidef)
    (root_factor (pinch_pos s hR.posSemidef)) hv hz hvz
  have he : drop s hM.posSemidef hR.posSemidef + drop s hM.posSemidef hA.posSemidef =
      2 * coinLoss s R A := relative_pinch_coin hR.posSemidef hA.posSemidef s
  apply (partner_slices hU hV _ DM DR _ LM LR (Dmap_shift s hA w) (Dmap_shift s hM z)).trans
  exact assemble_bounds (by unfold hs mass; positivity) ha hr he

/-- The explicit changes use the inverses of the positive midpoint
square roots before and after pinching. -/
theorem partner_estimate :
    let C := CFC.sqrt R
    let c := CFC.sqrt (pinch s R)
    let U := rootChange R A
    let V := rootChange (pinch s R) (pinch s A)
    let DR := Dmap s hR v
    let DM := Dmap s (coinMiddle_pd hR hA) z
    let LR := Lmap s hR v
    let LM := Lmap s (coinMiddle_pd hR hA) z
    (∑ b, hs (V * DR.submatrix (fun i => (b,i)) id * C -
      DM.submatrix (fun i => (b,i)) id * U * C)) +
    (∑ b, hs (LM.submatrix (fun i => (b,i)) id * V * c -
      U * LR.submatrix (fun i => (b,i)) id * c)) ≤
      36 * coinLoss s R A := by
  intro C c U V DR DM LR LM
  apply partner_comparison s hR hA hv hw hz hvz hwz (rootChange_roots hR hA)
  rw [pinch_coinMiddle]
  exact rootChange_roots (pinch_pd s hR) (pinch_pd s hA)

end
end Collision.CubeRoot.Kernel
