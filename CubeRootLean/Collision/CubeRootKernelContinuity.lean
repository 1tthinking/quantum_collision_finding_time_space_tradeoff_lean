module

public import Collision.CubeRootConvex
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic

/-! # Regularizing singular work states

Mixing with the uniform state preserves trace and makes every density
matrix positive definite. Continuity of the functional calculus lets the
regularization tend to zero, including at a singular limit.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Filter Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology BigOperators
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {R A : Matrix I I ℂ} {t : ℝ}

/-- Admix the uniform state with weight t. -/
def smooth (t : ℝ) (R : Matrix I I ℂ) :=
  (1-t) • R + (t / Fintype.card I) • (1 : Matrix I I ℂ)

@[simp] theorem smooth_zero (R : Matrix I I ℂ) : smooth 0 R = R := by simp [smooth]

omit [DecidableEq I] in
private theorem card_pos (htr : R.trace = 1) : 0 < Fintype.card I := by
  apply Fintype.card_pos_iff.mpr
  rcases isEmpty_or_nonempty I with he|hn
  · simp [Matrix.trace] at htr
  · exact hn

theorem smooth_trace (t : ℝ) (htr : R.trace = 1) : (smooth t R).trace = 1 := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos htr).ne'
  rw [smooth, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
    Matrix.trace_one, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring

theorem smooth_psd (hR : R.PosSemidef) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (smooth t R).PosSemidef :=
  (hR.smul (sub_nonneg.mpr ht')).add (PosSemidef.one.smul (by positivity))

theorem smooth_pd (hR : R.PosSemidef) (htr : R.trace = 1) (ht : 0 < t) (ht' : t < 1) :
    (smooth t R).PosDef := by
  have hn := card_pos htr
  rw [smooth, add_comm]
  exact (PosDef.one.smul (by positivity)).add_posSemidef (hR.smul (sub_nonneg.mpr ht'.le))

theorem smooth_tendsto (R : Matrix I I ℂ) :
    Tendsto (fun t => smooth t R) (𝓝[>] (0:ℝ)) (𝓝 R) := by
  have h : Continuous (fun t => smooth t R) := by unfold smooth; fun_prop
  simpa only [smooth_zero] using (h.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem smooth_eventually_psd (hR : R.PosSemidef) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (smooth t R).PosSemidef := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  exact smooth_psd hR (Set.mem_Ioi.mp ht).le ht'.le

theorem sqrt_smooth_tendsto (hR : R.PosSemidef) :
    Tendsto (fun t => CFC.sqrt (smooth t R)) (𝓝[>] (0:ℝ)) (𝓝 (CFC.sqrt R)) := by
  apply (CFC.continuousOn_sqrt R hR.nonneg).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨smooth_tendsto R, (smooth_eventually_psd hR).mono fun _ h => h.nonneg⟩

theorem entropy_cfc (hR : R.IsHermitian) :
    entropy R = (cfc negMulLog R).trace.re := by
  rw [entropy_spectrum hR, hR.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp

/-- Entropy is continuous on the full Hermitian subspace. -/
theorem entropy_continuousOn :
    ContinuousOn entropy {P : Matrix I I ℂ | P.IsHermitian} := by
  have hc : ContinuousOn (fun P : Matrix I I ℂ => cfc negMulLog P) {P | P.IsHermitian} :=
    continuousOn_id.cfc_of_mem_nhdsSet _ Filter.univ_mem
      (fun _ h => Matrix.isHermitian_iff_isSelfAdjoint.mp h) continuous_negMulLog.continuousOn
  have ht : Continuous (fun P : Matrix I I ℂ => P.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact (ht.comp_continuousOn hc).congr fun _ h => entropy_cfc h

theorem entropy_smooth_tendsto (hR : R.PosSemidef) :
    Tendsto (fun t => entropy (smooth t R)) (𝓝[>] (0:ℝ)) (𝓝 (entropy R)) := by
  apply (entropy_continuousOn R hR.isHermitian).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨smooth_tendsto R, (smooth_eventually_psd hR).mono fun _ h => h.isHermitian⟩

theorem smooth_expect {κ : Type} [Fintype κ] [Nonempty κ] (t : ℝ) (P : κ → Matrix I I ℂ) :
    (𝔼 k, smooth t (P k)) = smooth t (𝔼 k, P k) := by
  simp only [smooth, expect_add_distrib, ← smul_expect, Fintype.expect_const]

theorem coinInfo_smooth_tendsto (hR : R.PosSemidef) (hA : A.PosSemidef) :
    Tendsto (fun t => coinInfo (smooth t R) (smooth t A)) (𝓝[>] (0:ℝ)) (𝓝 (coinInfo R A)) := by
  let P (b : Bool) := if b then R else A
  have hp (b) : (P b).PosSemidef := by cases b <;> simp [P, hR, hA]
  have he (b : Bool) (t : ℝ) : (if b then smooth t R else smooth t A) = smooth t (P b) := by
    cases b <;> rfl
  simp only [coinInfo, he, smooth_expect]
  apply (entropy_smooth_tendsto (pos_expect P hp)).sub
  unfold Finset.expect
  apply Tendsto.const_smul
  exact tendsto_finsetSum _ fun b _ => entropy_smooth_tendsto (hp b)

variable [DecidableEq J] (s : I → J)

theorem pinch_smooth (t : ℝ) (R : Matrix I I ℂ) :
    pinch s (smooth t R) = smooth t (pinch s R) := by
  ext i j
  by_cases h : s i = s j
  · simp [pinch, smooth, h]
  · have hij : i ≠ j := fun e => h (congrArg s e)
    simp [pinch, smooth, h, Matrix.one_apply, hij]

theorem coinLoss_smooth_tendsto [Fintype J] (hR : R.PosSemidef) (hA : A.PosSemidef) :
    Tendsto (fun t => coinLoss s (smooth t R) (smooth t A)) (𝓝[>] (0:ℝ)) (𝓝 (coinLoss s R A)) := by
  simp only [coinLoss, pinch_smooth]
  exact (coinInfo_smooth_tendsto hR hA).sub
    (coinInfo_smooth_tendsto (pinch_pos s hR) (pinch_pos s hA))

end
end Collision.CubeRoot.Kernel
