module

public import Collision.CubeRootKernelPartner
public import Collision.CubeRootKernelEnergy
import Mathlib.Tactic

/-! # The two comparisons as intrinsic kernel energies

One finite Gram realization covers the states R, A and their midpoint.
The comparison bound is independent of this realization.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {R A : Matrix I I ℂ} (s : I → B)

theorem comparison_energy (hR : R.PosDef) (hA : A.PosDef) :
    let hM := coinMiddle_pd hR hA
    let C := CFC.sqrt R
    let c := CFC.sqrt (pinch s R)
    let U := rootChange R A
    let V := rootChange (pinch s R) (pinch s A)
    let x := specRatio s hR
    let y := specRatio s hM
    let P := specOp s hR
    let Q := specOp s hM
    energy (Sum.elim x y) (Sum.elim (fun i => V * P i * C) (-(fun i => Q i * U * C))) +
    energy (Sum.elim y x) (Sum.elim (fun i => (y i • (Q i)ᴴ) * V * c)
      (-(fun i => U * (x i • (P i)ᴴ) * c))) ≤ 36 * coinLoss s R A := by
  intro hM C c U V x y P Q
  let a := specRatio s hA
  let z := Sum.elim x (Sum.elim a y)
  have hx : ∀ i, 0 < x i := ratio_pos _ _
  have hy : ∀ i, 0 < y i := ratio_pos _ _
  have hz : ∀ i, 0 < z i := by
    rintro (i | i | i)
    · exact hx i
    · exact ratio_pos _ _ i
    · exact hy i
  obtain ⟨f,_,_,hf,_⟩ := mixed_exists z hz
  let u := fun i => f (.inl i)
  let v := fun i => f (.inr (.inl i))
  let w := fun i => f (.inr (.inr i))
  have hu : ∀ i j, pair (u i) (u j) = K (x i) (x j) := fun _ _ => hf _ _
  have hw : ∀ i j, pair (w i) (w j) = K (y i) (y j) := fun _ _ => hf _ _
  have huw : ∀ i j, pair (u i) (w j) = K (x i) (y j) := fun _ _ => hf _ _
  have hwu : ∀ i j, pair (w i) (u j) = K (y i) (x j) := fun _ _ => hf _ _
  have h := partner_estimate s hR hA (v := u) (w := v) (z := w) hu
    (fun _ _ => hf _ _) hw huw (fun _ _ => hf _ _)
  rw [energy_diff hx hy hu hw huw, energy_diff hy hx hw hu hwu]
  simpa only [Dmap, Lmap, expand_slice, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, hM, C, c, U, V, x, y, P, Q] using h

end
end Collision.CubeRoot.Kernel
