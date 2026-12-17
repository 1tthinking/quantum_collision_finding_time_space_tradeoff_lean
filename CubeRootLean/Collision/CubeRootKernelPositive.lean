module

public import Collision.CubeRootKernelOperator
public import Collision.CubeRootKernelWeighted
public import Collision.CubeRootKernelRows
public import Collision.CubeRootKernelConstants
public import Collision.CubeRootKernelContract
import Mathlib.Tactic

/-! # Simultaneous partner estimates on positive definite inputs

Use a single joint Gram realization and a common right correction. Neither
the error estimate nor the bounds on the operators require a lower bound
on the eigenvalues of the normalized states.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B κ : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype κ] {R : Matrix I I ℂ} {A : κ → Matrix I I ℂ}
    (s : I → B) {n : ℕ} {T : ℝ}

/-- The three cost inequalities before transferring from roots to rectangular messages. -/
def Costs (R : Matrix I I ℂ) (A : κ → Matrix I I ℂ) (T H : ℝ) (D : Matrix I I ℂ)
    (J Z : κ → Matrix I I ℂ) : Prop :=
  let C := CFC.sqrt R
  let W := fun k => CFC.sqrt (A k) * J k - C * D
  T * hs (C - C * D) ≤ 8 * ∑ k, coinInfo R (A k) ∧
  (∑ k, hs (W k)) ≤ 4 * ∑ k, coinInfo R (A k) ∧
  (∑ k, hs (W k - Z k * C)) ≤ H * ((∑ k, coinLoss s R (A k)) + 1)

set_option maxHeartbeats 1600000 in
theorem pd_partners (hn : 1 ≤ n) (hk : Fintype.card κ ≤ n) (ht : 0 < T)
    (hR : R.PosDef) (hA : ∀ k, (A k).PosDef) (hr : R.trace = 1) (ha : ∀ k, (A k).trace = 1) :
    ∃ (D : Matrix I I ℂ) (J Z : κ → Matrix I I ℂ),
      (∀ z, mass (Dᴴ *ᵥ z) ≤ mass z) ∧
      (∀ k z, mass ((J k)ᴴ *ᵥ z) ≤ 2 * mass z) ∧
      (∀ k, pinch s (Z k) = Z k) ∧ LeftCap Z (partnerConstant n * T) ∧
      Costs s R A T (partnerConstant n) D J Z := by
  classical
  let l := logBudget n
  let G := sectorResolution s hR
  let E := fun k => sectorResolution s (coinMiddle_pd hR (hA k))
  let V := fun k => rootChange (pinch s R) (pinch s (A k))
  let U := fun k => rootChange R (A k)
  let M := fun k => CFC.sqrt (coinMiddle R (A k))
  let C := CFC.sqrt R
  let P := fun k => blockOp (E k) G (V k)
  let x (a : κ × I × I) := blockRatio (E a.1) G a.2
  have hx : ∀ i, 0 < x i := fun i => blockRatio_pos (E i.1) G _
  have hV (p : κ × I × I) (k : κ) (i j : I) (h : s i ≠ s j) :
      embedRows P p (k,i) j = 0 := by
    have he : pinch s (P k p.2) = P k p.2 :=
      blockOp_fixed s (E k) G (fun _ => fixed s _) (fun _ => fixed s _)
        (change_fixed s hR (hA k)) _
    have hz := congrFun (congrFun he i) j
    simp [pinch, h] at hz
    simp [embedRows, ← hz]
  have hm : (rowBlocks M)ᴴ = rowBlocks M :=
    rowBlocks_hermitian M (fun _ => (CFC.sqrt_nonneg _).isSelfAdjoint)
  have hl : 1 ≤ l := logBudget_one hn
  obtain ⟨g,f,_,_,hf,D,J,Z,hd,hj,hz,hcap,hi,hmass,herr⟩ :=
    window_operator s (embedRows P) hV hR hA x hx hm ht hl
  have hr' : R.trace.re ≤ 1 := by rw [hr]; simp
  have ha' (k) : (A k).trace.re ≤ 1 := by rw [ha k]; simp
  refine ⟨D,J,Z,hd,hj,hz,?_,?_,hmass,?_⟩
  · intro z
    exact (hcap z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (partnerConstant_bounds hn).2 ht.le) (Resolvent.mass_nonneg z))
  · apply hi.trans
    rw [embedRows_hs, Finset.mul_sum]
    exact sum_le_sum fun k _ => partner_mass s hR (hA k) hr (ha k) (fun i => f (k,i))
      (fun i j => hf (k,i) (k,j))
  · apply herr.trans
    rw [embedRows_error, embedRows_recovery P (fun i => window l (x i)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply le_trans _ (correction_sum hn hk (fun k => coinLoss s R (A k))
      (fun k => coinLoss_nonneg s hR.posSemidef (hA k).posSemidef hr (ha k)))
    refine sum_le_sum fun k _ => ?_
    have hh := weighted_residual s hR (hA k) hr' (exp_pos (-l)) (fun i => f (k,i))
      (fun i j => hf (k,i) (k,j))
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
      (mul_le_mul_of_nonneg_left (window_recovered s hR (hA k) hr' (ha' k) hl) (by norm_num))

end
end Collision.CubeRoot.Kernel
