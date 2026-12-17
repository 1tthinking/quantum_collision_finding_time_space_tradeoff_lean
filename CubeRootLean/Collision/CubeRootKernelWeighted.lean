module

public import Collision.CubeRootKernelResidual
public import Collision.CubeRootKernelVector
public import Collision.CubeRootKernelSequence
import Mathlib.Tactic

/-! # Weighted comparison from the finite moment sequence

The residual has an expansion on each normalized moment. All orders have
bounded energy by the same two spectral mass identities. Interpolation
therefore costs at most a squared logarithm in the tolerance.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {ι I β B : Type} [Fintype ι] [Fintype I] [Fintype β]
    [DecidableEq I] [Fintype B] [DecidableEq B]
    {R A : Matrix I I ℂ} (s : I → B)

omit [Fintype ι] in
theorem gram_identical {x : ι → ℝ} {g : ι → β → ℝ} {k : ℝ → ℝ → ℝ}
    (h : ∀ i j, pair (g i) (g j) = k (x i) (x j)) {i j : ι} (he : x i = x j) :
    g i = g j := by
  have hz : ∑ b, (g i b - g j b)^2 = 0 := by
    have heq : (∑ b, (g i b - g j b)^2) =
        pair (g i) (g i) - 2 * pair (g i) (g j) + pair (g j) (g j) := by
      rw [pair, pair, pair, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq, h, h, h, he]
    ring
  funext b
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hz b (mem_univ _)))

theorem residual_moment (hR : R.PosDef) (hA : A.PosDef) (hr : R.trace.re ≤ 1)
    (a : ℕ) (v : I × I → β → ℝ)
    (hv : let x := blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR)
          ∀ i j, pair (v i) (v j) = w a a (x i) (x j)) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let G := sectorResolution s hR
    let V := rootChange (pinch s R) (pinch s A)
    ‖expandVec v (residual s R (coinMiddle R A) E G V)‖ ≤ 6 := by
  intro E G V
  have hv' (i j : I × I) (he : E.val i.1 = E.val j.1) (hg : G.val i.2 = G.val j.2) :
      v i = v j := by
    apply gram_identical (x := blockRatio E G) (k := w a a) hv
    rw [blockRatio, blockRatio, he, hg]
  have hd (i) : pair (v i) (v i) ≤ 1 := by
    rw [hv]
    exact w_diag_le a (blockRatio_pos E G i)
  have h := residual_mass s E G (fun _ => fixed s _) (fun _ => fixed s _)
    (change_fixed s hR hA) hR.posSemidef (coinMiddle_pd hR hA).posSemidef v hv' hd
  have hc := Resolvent.hs_left (rootChange_roots (pinch_pd s hR) (pinch_pd s hA)).cap
    (CFC.sqrt (pinch s R))
  have he : hs (CFC.sqrt (pinch s R)) = R.trace.re := by
    rw [hs_trace, show (CFC.sqrt (pinch s R))ᴴ = CFC.sqrt (pinch s R) from
      (CFC.sqrt_nonneg _).isSelfAdjoint, CFC.sqrt_mul_sqrt_self _ (pinch_pd s hR).posSemidef.nonneg,
      pinch_trace]
  rw [he] at hc
  apply le_of_sq_le_sq _ (by norm_num)
  rw [expandVec_norm_sq]
  exact h.trans (by linarith only [hc,hr])

omit [DecidableEq I] in
theorem second_moment {x : ι → ℝ} {v : ι → β → ℝ}
    (hv : ∀ i j, pair (v i) (v j) = w 1 1 (x i) (x j)) (D : ι → Matrix I I ℂ)
    {γ : Type} [Fintype γ] (f : ι → γ → ℝ)
    (hf : ∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) :
    hs (expand f D) = 4 * ‖expandVec v D‖^2 := by
  rw [expandVec_norm_sq, hs_expand, hs_expand]
  simp only [hf, hv, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  norm_num [w, Nat.factorial]
  ring

/-- The weighted spectral error (5) for one partner. The additive δ²
can be chosen inverse polynomially small. -/
theorem weighted_residual (hR : R.PosDef) (hA : A.PosDef) (hr : R.trace.re ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (f : I × I → β → ℝ)
    (hf : let x := blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR)
          ∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let G := sectorResolution s hR
    let V := rootChange (pinch s R) (pinch s A)
    hs (expand f (blockOp E G V) * CFC.sqrt R -
      expand (divided (blockRatio E G) f) (fun i => CFC.sqrt (coinMiddle R A) * blockOp E G V i)) ≤
      (1 + 16*((1 + log (max (6/δ) 1))*exp 1)^2) * (72 * coinLoss s R A + δ^2) := by
  intro E G V
  let D := residual s R (coinMiddle R A) E G V
  let x := blockRatio E G
  let n := interpolationOrder 6 δ
  obtain ⟨hn, hM, hu⟩ := interpolationOrder_bounds 6 hd
  have hx : ∀ i, 0 < x i := blockRatio_pos E G
  obtain ⟨g,hg⟩ := moments_exists x hx n
  let v := fun a => expandVec (g a) D
  have hv (a : ℕ) (ha : a ≤ n) : ‖v a‖ ≤ 6 :=
    residual_moment s hR hA hr a (g a) (hg a a ha ha)
  have hi := sequence_interpolation v (expandVec_skew D hx hg) hv hn hd hM
  have he : ‖v 0‖^2 ≤ 72 * coinLoss s R A := by
    have h0 : ∀ i j, pair (g 0 i) (g 0 j) = K (x i) (x j) := by
      intro i j
      rw [hg 0 0 (Nat.zero_le _) (Nat.zero_le _), w_zero]
    rw [show ‖v 0‖^2 = hs (expand (g 0) D) from expandVec_norm_sq _ _, ← energy_expand h0]
    exact residual_energy s hR hA
  rw [← expand_residual, second_moment (hg 1 1 hn hn) D f hf]
  apply hi.trans
  exact mul_le_mul (by gcongr) (add_le_add_left he _) (by positivity) (by positivity)

end
end Collision.CubeRoot.Kernel
