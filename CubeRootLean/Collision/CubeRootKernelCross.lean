module

public import Collision.CubeRootKernelIntegral
import Mathlib.Tactic

/-! # Cross terms in the rational pinching estimate

The two spectral expansions may have different finite index sets. The
first discrepancy has a centered Gram matrix. In the second discrepancy
the mixed coefficients acquire the ratio `y / x`. This converts the sum
of the two comparison costs into the logarithmic entropy difference.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Real
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def weighted (k : ℝ → ℝ → ℝ) (x : I → ℝ) (y : J → ℝ) (A : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, k (x i) (y j) * A i j

/-- The two self contributions minus the two equal mixed contributions. -/
def difference (k : ℝ → ℝ → ℝ) (x : I → ℝ) (y : J → ℝ)
    (PP : I → I → ℝ) (QQ : J → J → ℝ) (PQ : I → J → ℝ) : ℝ :=
  weighted k x x PP + weighted k y y QQ - 2 * weighted k x y PQ

/-- Real Gram coefficients of the first family and the negative of the second. -/
def signedGram (PP : I → I → ℝ) (QQ : J → J → ℝ) (PQ : I → J → ℝ) :
    I ⊕ J → I ⊕ J → ℝ
  | .inl i, .inl j => PP i j
  | .inr i, .inr j => QQ i j
  | .inl i, .inr j => -PQ i j
  | .inr i, .inl j => -PQ j i

theorem difference_eq (k : ℝ → ℝ → ℝ) (x : I → ℝ) (y : J → ℝ)
    (PP : I → I → ℝ) (QQ : J → J → ℝ) (PQ : I → J → ℝ)
    (hs : ∀ i j, k (y j) (x i) = k (x i) (y j)) :
    difference k x y PP QQ PQ =
      weighted k (Sum.elim x y) (Sum.elim x y) (signedGram PP QQ PQ) := by
  have he : (∑ j, ∑ i, k (y j) (x i) * PQ i j) = ∑ i, ∑ j, k (x i) (y j) * PQ i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  simp only [difference, weighted, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    signedGram, mul_neg, sum_neg_distrib, sum_add_distrib, he]
  ring

variable {x : I → ℝ} {y : J → ℝ} {t : ℝ}
    {DPP LPP : I → I → ℝ} {DQQ LQQ : J → J → ℝ} {DPQ LPQ : I → J → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hdp : weighted H x x DPP = 0) (hdq : weighted H y y DQQ = 0)
    (hlp : weighted K x x LPP = t) (hlq : weighted K y y LQQ = t)
    (ht : ∑ i, ∑ j, DPQ i j = t)
    (hr : ∀ i j, LPQ i j = (y j / x i) * DPQ i j)

include hx hy hdp hdq hlp hlq ht hr

/-- Exact cancellation of the self terms and the mixed constant.
The remaining coefficient is the logarithm of a squared ratio. -/
theorem cross_identity :
    -(1/2) * difference H x y DPP DQQ DPQ + difference K x y LPP LQQ LPQ =
      ∑ i, ∑ j, 2 * log (x i / y j) * DPQ i j := by
  rw [difference, difference, hdp, hdq, hlp, hlq, ← ht]
  have he : (∑ i, ∑ j, 2 * log (x i / y j) * DPQ i j) =
      weighted H x y DPQ + 2 * (∑ i, ∑ j, DPQ i j) - 2 * weighted K x y LPQ := by
    simp only [weighted, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hr i j, ← H_K_log (hx i) (hy j)]
    ring
  rw [he]
  ring

/-- A common positive kernel controls both errors. Only the first
family of coefficients needs the centering and positivity conditions. -/
theorem cross_bound
    (hrow : ∀ i, ∑ j, signedGram DPP DQQ DPQ i j = 0)
    (hcol : ∀ j, ∑ i, signedGram DPP DQQ DPQ i j = 0)
    (hpos : ∀ u : I ⊕ J → ℝ, 0 ≤ ∑ i, ∑ j, (u i * u j) * signedGram DPP DQQ DPQ i j) :
    difference K x y DPP DQQ DPQ + difference K x y LPP LQQ LPQ ≤
      ∑ i, ∑ j, 2 * log (x i / y j) * DPQ i j := by
  rw [← cross_identity hx hy hdp hdq hlp hlq ht hr]
  refine add_le_add ?_ le_rfl
  rw [difference_eq _ _ _ _ _ _ (fun i j => K_symm (hy j) (hx i)),
    difference_eq _ _ _ _ _ _ (fun i j => H_symm (hy j) (hx i))]
  have hz (i : I ⊕ J) : 0 < Sum.elim x y i := by
    cases i with
    | inl i => exact hx i
    | inr j => exact hy j
  exact sum_K_le _ _ hz
    (H_negative_type _ _ (fun i => sqrt_pos.mpr (hz i)) hrow hcol hpos)
    (sum_eq_zero fun i _ => hrow i)

end
end Collision.CubeRoot.Kernel
