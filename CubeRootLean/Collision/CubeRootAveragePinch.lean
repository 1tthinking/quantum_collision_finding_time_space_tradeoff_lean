module

public import Collision.CubeRootCharge
public import Collision.CubeRootContinuity
public import Collision.CubeRootDomination
import Mathlib.Tactic

/-! # Stability of the averaged fit under a row measurement

The comparison matrix acts on the left and has no entries between
distinct sectors. A finer tag measurement can be used at the same
cost whenever it leaves the two measured Gram matrices unchanged.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K B D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype B] [Fintype D]
    [DecidableEq I] [DecidableEq K] [DecidableEq B] [DecidableEq D]
    (X : Matrix I J ℂ) (Y : Matrix I K ℂ) (g : I → B)
    {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef)
    {u : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem continuous_pinch : Continuous (pinch g : Matrix I I ℂ → Matrix I I ℂ) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : g i = g j
  · simp only [pinch, Matrix.of_apply, ite_eq_left h]
    exact continuous_id.matrix_elem i j
  · simp only [pinch, Matrix.of_apply, ite_eq_right h]
    exact continuous_const

theorem continuousOn_blockFit :
    ContinuousOn (blockFit g hq hp) (Set.Ioi 0) :=
  (continuous_pinch g).comp_continuousOn (continuousOn_fit _ _)

def sectorMap (u : ℝ) :=
  averageOutput (1 : Matrix I I ℂ) (blockFit g hq hp) u

theorem sectorMap_mul (hu : 0 < u) :
    sectorMap g hq hp u * Y = averageOutput Y (blockFit g hq hp) u := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix I K ℂ :=
    { toFun := fun A => A * Y
      map_add' := fun A B => Matrix.add_mul A B Y
      map_smul' := fun c A => Matrix.smul_mul _ _ _ }
  have hi := (continuousOn_produced (1 : Matrix I I ℂ) _ hu (continuousOn_blockFit g hq hp)).intervalIntegrable_of_Icc
    (by norm_num : (1:ℝ) ≤ 2) (μ := volume)
  refine (L.toContinuousLinearMap.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro a _
  change produced (1 : Matrix I I ℂ) _ a u * Y = produced Y _ a u
  rw [produced, produced, Matrix.smul_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]

theorem sectorMap_fixed (hu : 0 < u) :
    pinch g (sectorMap g hq hp u) = sectorMap g hq hp u := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ :=
    { toFun := pinch g
      map_add' := fun A B => by ext i j; by_cases h : g i = g j <;> simp [pinch,h]
      map_smul' := fun c A => by ext i j; by_cases h : g i = g j <;> simp [pinch,h] }
  have hi := (continuousOn_produced (1 : Matrix I I ℂ) _ hu (continuousOn_blockFit g hq hp)).intervalIntegrable_of_Icc
    (by norm_num : (1:ℝ) ≤ 2) (μ := volume)
  refine (L.toContinuousLinearMap.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro a _
  change pinch g (produced (1 : Matrix I I ℂ) _ a u) = produced _ _ a u
  rw [produced, Matrix.mul_one]
  ext i j
  by_cases h : g i = g j
  · simp [pinch, h]
  · have hn : i ≠ j := fun e => h (congrArg g e)
    simp [pinch, blockFit, h, Matrix.one_apply, hn]

def drop (g : I → B) (hq : Q.PosSemidef) (hp : P.PosSemidef) :=
  relative hq hp - relative (pinch_pos g hq) (pinch_pos g hp)

theorem average_pinch (hu : 0 < u) (hr : ∃ R, Y = X * R) :
    hs (X * average X Y u - sectorMap g (gram_pos X) (gram_pos Y) u * Y) ≤
      8 * drop g (gram_pos X) (gram_pos Y) := by
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨hi,hv⟩ := pinch_integral g (gram_pos X) (gram_pos (X * R))
    (supported_right X R) (supported_pinch_right X R g)
  rw [sectorMap_mul _ _ _ _ hu, drop, ← hv]
  exact average_error _ _ _ hu (continuousOn_blockFit _ _ _)
    (fun _ h => pinch_error _ _ _ h) hi

theorem drop_eq (f : I → D) (hq' : pinch f Q = pinch g Q) (hp' : pinch f P = pinch g P) :
    drop f hq hp = drop g hq hp := by
  have he {A A' B B' : Matrix I I ℂ} (a : A.PosSemidef) (a' : A'.PosSemidef)
      (b : B.PosSemidef) (b' : B'.PosSemidef) (ea : A = A') (eb : B = B') :
      relative a b = relative a' b' := by subst A' B'; rfl
  exact congrArg (relative hq hp - ·) (he _ _ _ _ hq' hp')

theorem average_tag (f : I → D) (hu : 0 < u) (hr : ∃ R, Y = X * R)
    (hx : pinch f (gram X) = pinch g (gram X)) (hy : pinch f (gram Y) = pinch g (gram Y)) :
    ∃ V : Matrix I I ℂ, pinch f V = V ∧
      hs (X * average X Y u - V * Y) ≤ 8 * drop g (gram_pos X) (gram_pos Y) := by
  rw [← drop_eq g _ _ f hx hy]
  exact ⟨_, sectorMap_fixed f _ _ hu, average_pinch X Y f hu hr⟩

end
end Collision.CubeRoot.LocalFit
