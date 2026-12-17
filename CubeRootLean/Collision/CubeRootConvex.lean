module

public import Collision.CubeRootSSA
public import Collision.CubeRootCopy
public import Collision.CubeRootInformation
import Mathlib.Tactic

/-! # Loss of coin information under a measurement

The entropy increase from pinching is convex by strong subadditivity.
The Jensen gap is the information lost when the sectors are read. A
refinement of those sectors can only increase this loss.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Function
open scoped ComplexOrder BigOperators NNRat
noncomputable section

variable {I R J : Type} [Fintype I] [Nonempty I] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

omit [DecidableEq R] in
theorem trace_expect_one (A : I → Matrix R R ℂ) (ht : ∀ i, (A i).trace = 1) :
    (𝔼 i, A i).trace = 1 := by
  have h : (𝔼 i, A i).trace = 𝔼 i, (A i).trace := by
    simp only [expect, Matrix.trace_smul, Matrix.trace_sum]
  simp [h, ht]

def pinchCost (g : R → J) (P : Matrix R R ℂ) := entropy (pinch g P) - entropy P

theorem pinchCost_convex (g : R → J) (A : I → Matrix R R ℂ)
    (ha : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) :
    pinchCost g (𝔼 i, A i) ≤ 𝔼 i, pinchCost g (A i) := by
  classical
  have h := entropy_forget (fun i => sectorCopy g (A i))
    (fun i => sectorCopy_pos g (ha i)) (fun i => (sectorCopy_trace g _).trans (ht i))
  simpa only [sectorCopy_expect, sectorCopy_traceRight,
    sectorCopy_entropy g (pos_expect A ha), sectorCopy_entropy g (ha _), pinchCost] using h

omit [Fintype R] [DecidableEq R] [Fintype J] [Nonempty I] in
theorem pinch_expect (g : R → J) (A : I → Matrix R R ℂ) :
    pinch g (𝔼 i, A i) = 𝔼 i, pinch g (A i) := by
  ext a b
  have h := map_expect ((Matrix.entryLinearMap ℂ ℂ a b).restrictScalars ℚ≥0)
    (fun i => pinch g (A i)) univ
  refine Eq.trans ?_ h.symm
  change pinch g (𝔼 i, A i) a b = 𝔼 i, pinch g (A i) a b
  by_cases hab : g a = g b
  · simp only [pinch, Matrix.of_apply, hab, ite_true]
    exact map_expect ((Matrix.entryLinearMap ℂ ℂ a b).restrictScalars ℚ≥0) A univ
  · simp [pinch, hab]

def coinLoss (g : R → J) (P Q : Matrix R R ℂ) :=
  coinInfo P Q - coinInfo (pinch g P) (pinch g Q)

omit [Fintype J] in
theorem coinLoss_eq (g : R → J) (P Q : Matrix R R ℂ) :
    coinLoss g P Q =
      (𝔼 b : Bool, pinchCost g (if b then P else Q)) -
        pinchCost g (𝔼 b : Bool, if b then P else Q) := by
  simp only [coinLoss, coinInfo, pinchCost, pinch_expect, apply_ite (pinch g),
    expect_sub_distrib]
  ring

variable {P Q : Matrix R R ℂ}

theorem coinLoss_nonneg (g : R → J) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : P.trace = 1) (ht' : Q.trace = 1) : 0 ≤ coinLoss g P Q := by
  rw [coinLoss_eq, sub_nonneg]
  exact pinchCost_convex g (fun b : Bool => if b then P else Q)
    (by intro b; cases b <;> simp [hp,hq]) (by intro b; cases b <;> simp [ht,ht'])

theorem coinLoss_mono (g f : R → J) (h : ∀ {i j : R}, f i = f j → g i = g j)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (ht : P.trace = 1) (ht' : Q.trace = 1) :
    coinLoss g P Q ≤ coinLoss f P Q := by
  have he (M : Matrix R R ℂ) : pinch f (pinch g M) = pinch f M := by
    ext i j
    by_cases hij : f i = f j
    · simp [pinch,hij,h hij]
    · simp [pinch,hij]
  have c := coinLoss_nonneg f (pinch_pos g hp) (pinch_pos g hq)
    ((pinch_trace g _).trans ht) ((pinch_trace g _).trans ht')
  rw [coinLoss, he, he] at c
  exact sub_le_sub_left (sub_nonneg.mp c) _

theorem coinLoss_le (g : R → J) (A : I → Matrix R R ℂ)
    (ha : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) :
    (𝔼 i, 𝔼 j, coinLoss g (A i) (A j)) ≤
      (𝔼 i, pinchCost g (A i)) - pinchCost g (𝔼 i, A i) := by
  let M (i j : I) := 𝔼 b : Bool, if b then A i else A j
  have hm (i j) : (M i j).PosSemidef := by
    apply pos_expect
    intro b
    cases b <;> simp [ha]
  have tm (i j) : (M i j).trace = 1 := by
    apply trace_expect_one
    intro b
    cases b <;> simp [ht]
  have hn : pinchCost g (𝔼 i, A i) ≤ 𝔼 i, 𝔼 j, pinchCost g (M i j) := by
    rw [← coin_mean A]
    apply (pinchCost_convex g (fun i => 𝔼 j, M i j) (fun i => pos_expect _ (hm i))
      (fun i => trace_expect_one _ (tm i))).trans
    exact expect_le_expect fun i _ => pinchCost_convex g (M i) (hm i) (tm i)
  simp only [coinLoss_eq, expect_sub_distrib, apply_ite (pinchCost g)]
  rw [coin_mean (fun i => pinchCost g (A i))]
  exact sub_le_sub le_rfl hn

end
end Collision.CubeRoot
