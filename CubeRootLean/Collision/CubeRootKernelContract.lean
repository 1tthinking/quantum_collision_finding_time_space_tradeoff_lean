module

public import Collision.CubeRootKernelTransport
public import Collision.CubeRootKernelAverage
public import Collision.CubeRootKernelWindowRoot
import Mathlib.Tactic

/-! # Contracting the feature coordinate on a finite window

Both changes share a single realization of the Gram kernel. Contracting
their difference with the window vector costs its squared norm. Only the
full change needs a tail estimate to recover the unweighted comparison.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J K' β : Type} [Fintype I] [Fintype J] [Fintype β]

omit [Fintype I] [Fintype J] in
theorem recover_sub (w : β → ℝ) (A B : Matrix (β × I) J ℂ) :
    recover w (A - B) = recover w A - recover w B := by
  ext i j
  simp only [recover, of_apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

omit [Fintype I] in
theorem recover_mul (w : β → ℝ) (A : Matrix (β × I) J ℂ) (C : Matrix J K' ℂ) :
    recover w (A * C) = recover w A * C := by
  ext i j
  simp only [recover, of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

theorem recover_hs (w : β → ℝ) (A : Matrix (β × I) J ℂ) :
    hs (recover w A) ≤ pair w w * hs A := by
  classical
  have he {α : Type} [Fintype α] (X : Matrix α J ℂ) :
      hs X = ∑ j, mass (X.col j) := sum_comm
  rw [he, he, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [Matrix.mulVec_single_one] using recover_cap w A (Pi.single j 1)

variable {B : Type} [DecidableEq I] [Fintype B] [DecidableEq B]
    {R A : Matrix I I ℂ} (s : I → B) (hR : R.PosDef) (hA : A.PosDef) {L : ℝ}

/-- Contract the first transported error using the same scalar window
on the pinched and full spectral ratios. -/
theorem window_contract (hL : 1 ≤ L) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let F := spectral hR
    let G := sectorResolution s hR
    let H := spectral (coinMiddle_pd hR hA)
    let V := rootChange (pinch s R) (pinch s A)
    let U := rootChange R A
    let C := CFC.sqrt R
    hs ((∑ i, window L (blockRatio E G i) • blockOp E G V i) * C -
      (∑ i, window L (blockRatio H F i) • blockOp H F U i) * C) ≤
      (4 * L * exp 1)^2 * (36 * coinLoss s R A) := by
  intro E F G H V U C
  let x := Sum.elim (blockRatio E G) (blockRatio H F)
  have hx : ∀ i, 0 < x i := by
    rintro (i|i) <;> exact blockRatio_pos _ _ i
  obtain ⟨g,_,_,hg,_⟩ := mixed_exists x hx
  obtain ⟨w,hw,hcap⟩ := window_vector x hx g hg hL
  let v := fun i => g (.inl i)
  let u := fun i => g (.inr i)
  have hv : ∀ i, pair w (v i) = window L (blockRatio E G i) := fun i => hw (.inl i)
  have hu : ∀ i, pair w (u i) = window L (blockRatio H F i) := fun i => hw (.inr i)
  have ht := transport_bound s hR hA v u (fun _ _ => hg _ _) (fun _ _ => hg _ _)
    (fun _ _ => hg _ _)
  let D := expand v (blockOp E G V) * C - expand u (blockOp H F U) * C
  have hn {α : Type} [Fintype α] (X : Matrix α I ℂ) : 0 ≤ hs X :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hd : hs D ≤ 36 * coinLoss s R A := (le_add_of_nonneg_right (hn _)).trans ht
  have he := (recover_hs w D).trans
    (mul_le_mul hcap hd (hn D) (sq_nonneg _))
  simpa only [D, recover_sub, recover_mul, recover_expand, hv, hu] using he

/-- Recover the full midpoint change. The second summand is the explicit
window tail for one partner with subnormalized input states. -/
theorem window_recovered (hr : R.trace.re ≤ 1) (ha : A.trace.re ≤ 1) (hL : 1 ≤ L) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let G := sectorResolution s hR
    let V := rootChange (pinch s R) (pinch s A)
    let U := rootChange R A
    let C := CFC.sqrt R
    hs ((∑ i, window L (blockRatio E G i) • blockOp E G V i) * C - U * C) ≤
      2 * ((4 * L * exp 1)^2 * (36 * coinLoss s R A) +
        (24 * exp 1 * L^2 * exp (-L))^2 * 64) := by
  intro E G V U C
  let F := spectral hR
  let H := spectral (coinMiddle_pd hR hA)
  let X := (∑ i, window L (blockRatio E G i) • blockOp E G V i) * C
  let Y := (∑ i, window L (blockRatio H F i) • blockOp H F U i) * C
  change hs (X - U * C) ≤ _
  rw [show X - U * C = (X - Y) + (Y - U * C) by abel]
  exact (hs_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (window_contract s hR hA hL) (window_root hR hA hr ha hL)) (by norm_num))

end
end Collision.CubeRoot.Kernel
