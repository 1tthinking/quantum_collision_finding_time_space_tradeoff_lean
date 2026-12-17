module

public import Collision.CubeRootKernelResidual
import Mathlib.Tactic

/-! # Energy and feasibility of the explicit partner changes

The full changes give a midpoint family. The second feature family has
squared norm two, so its pinched weighted mass costs at most eight times
the original coin information.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {I κ L W B β : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype W]
  {R A : Matrix I I ℂ}

theorem rootChange_energy (hR : R.PosDef) (hA : A.PosDef) :
    hs (rootChange R A * CFC.sqrt R) ≤ 4 * coinInfo R A := by
  let S := CFC.sqrt (coinMiddle R A)
  have hm := coinMiddle_pd hR hA
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff _ hm.posSemidef.nonneg).mpr hm.isUnit
  have hS : S.PosDef := (CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit.mpr hu
  have hd := S.isUnit_iff_isUnit_det.mp hu
  have hr := S.mul_nonsing_inv hd
  have hl := S.nonsing_inv_mul hd
  exact (midpoint_explicit hR.posSemidef hA.posSemidef hS.inv.isHermitian.eq
    (hr.trans hl.symm) (by change S * S⁻¹ * S = S; rw [hr, Matrix.one_mul])).2.1

theorem rootChange_family (X : Matrix I L ℂ) (Y : κ → Matrix I W ℂ)
    (hR : (X * Xᴴ).PosDef) (hA : ∀ k, (Y k * (Y k)ᴴ).PosDef) :
    MidpointFamily X Y (fun k => rootChange (X * Xᴴ) (Y k * (Y k)ᴴ)) := by
  refine ⟨fun k => (rootChange_roots hR (hA k)).cap,
    fun k => rootChange_energy hR (hA k), ?_⟩
  intro k
  let S := CFC.sqrt (coinMiddle (X * Xᴴ) (Y k * (Y k)ᴴ))
  obtain ⟨V, _, hV, _⟩ := polar_factor (Y k)
  refine ⟨Vᴴ * S⁻¹ * CFC.sqrt (X * Xᴴ), ?_⟩
  rw [rootChange, midpointChange, add_sub_cancel, hV,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

variable [Fintype β]

theorem pair_eq_self {u v : β → ℝ} (hu : pair u u = pair u v)
    (hv : pair v v = pair u v) : u = v := by
  have hz : ∑ i, (u i - v i)^2 = 0 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    simp only [sq]
    unfold pair at hu hv
    linarith
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ i)))

variable [Fintype B] [DecidableEq B] (s : I → B)

theorem partner_mass (hR : R.PosDef) (hA : A.PosDef) (hr : R.trace = 1)
    (ha : A.trace = 1) (f : I × I → β → ℝ)
    (hf : let x := blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR)
          ∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let G := sectorResolution s hR
    let V := rootChange (pinch s R) (pinch s A)
    hs (expand f (blockOp E G V) * CFC.sqrt R) ≤ 8 * coinInfo R A := by
  intro E G V
  let x := blockRatio E G
  change ∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j) at hf
  have he (i j : I × I) (hi : E.val i.1 = E.val j.1) (hj : G.val i.2 = G.val j.2) :
      f i = f j := by
    have hx : x i = x j := by simp only [x, blockRatio, hi, hj]
    exact pair_eq_self (by rw [hf, hf, hx]) (by rw [hf, hf, hx])
  have hd (i : I × I) : pair (f i) (f i) ≤ 2 := by
    have hx : 0 < x i := blockRatio_pos _ _ i
    rw [hf, K_self, mul_one, div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have hu := rootChange_energy (pinch_pd s hR) (pinch_pd s hA)
  have hc := coinLoss_nonneg s hR.posSemidef hA.posSemidef hr ha
  rw [coinLoss] at hc
  rw [block_mass_right s E G (block_fixed s _) (block_fixed s _)
    (change_fixed s hR hA) hR.posSemidef f he]
  apply (block_mass_le E G V f he hd).trans
  unfold V
  linarith only [hu, hc]

end
end Collision.CubeRoot.Kernel
