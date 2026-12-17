module

public import Collision.CubeRootPartner
public import Collision.CubeRootMidpoint
import Mathlib.Tactic

/-! # From individual midpoint changes to a common input

The individual changes are chosen before the simultaneous approximation.
Only their stack needs to be controlled by the estimates (comm), (weighted)
and (average). The squared mass of the changed messages is charged directly
to the sum of the fair-coin informations.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J K L M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
  [DecidableEq I]

/-- The three properties needed from the change at a single partner. -/
structure MidpointFamily (X : Matrix I L ℂ) (Y : K → Matrix I M ℂ)
    (U : K → Matrix I I ℂ) : Prop where
  cap : ∀ k x, mass (U k *ᵥ x) ≤ 9 * mass x
  energy : ∀ k, hs (U k * CFC.sqrt (X * Xᴴ)) ≤ 4 * coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ)
  columns : ∀ k, ∃ D : Matrix M I ℂ, (1 + U k) * CFC.sqrt (X * Xᴴ) = Y k * D

omit [Fintype K] in
theorem midpoint_family (X : Matrix I L ℂ) (Y : K → Matrix I M ℂ) :
    ∃ U, MidpointFamily X Y U := by
  choose U hcap hen hcol using fun k =>
    midpoint_map (posSemidef_self_mul_conjTranspose X) (Y k)
  exact ⟨U,hcap,hen,hcol⟩

variable {T a : ℝ} {H : Matrix I I ℂ} {G F E : Matrix J I ℂ}
  {X : Matrix I L ℂ} {Y : K → Matrix I M ℂ} {U : K → Matrix I I ℂ}

/-- The common right multiplications and all three bounds of (lateeq)
before averaging. The mixed error and the approximation error remain
visible separately on the last line. -/
theorem MidpointFamily.partner (hU : MidpointFamily X Y U) (V : K → Matrix I I ℂ)
    (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) (hF : H = Gᴴ * F)
    (hE : let C := CFC.sqrt (X * Xᴴ)
          H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G)
    (ha : 0 ≤ a) (havg : ∀ x, ∑ k, mass (V k *ᵥ x) ≤ a * mass (G *ᵥ x)) :
    let C := CFC.sqrt (X * Xᴴ)
    let B := (1 + T⁻¹ • H)⁻¹
    let Z := fun k => V k * B
    ∃ (X' : Matrix I L ℂ) (W : K → Matrix I L ℂ),
      (∃ R : Matrix L L ℂ, X' = X * R) ∧
      (∀ k, ∃ R : Matrix M L ℂ, X' + W k = Y k * R) ∧
      LeftCap Z (a*T) ∧
      T * hs (X - X') ≤ hs (F * C) ∧
      (∑ k, hs (W k)) ≤ 4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
      (∑ k, hs (W k - Z k * X)) ≤ 8 * a * hs E + 2 * ∑ k, hs (V k * C - U k * C) := by
  obtain ⟨X', W, hx, hw, hz, hin, hm, herr⟩ :=
    partner_of_inverse X Y U V ht hG hF hE ha havg hU.columns
  refine ⟨X', W, hx, hw, hz, hin, hm.trans ?_, herr⟩
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ => hU.energy k

end
end Collision.CubeRoot
