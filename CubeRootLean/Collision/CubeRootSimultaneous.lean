module

public import Collision.CubeRootPartnerSingle
public import Collision.CubeRootDiagonal
import Mathlib.Tactic

/-! # Combined partner estimates

The individual changes come from the two adjoint fits. The common
inverse acts on the stack of sector maps. A residual E accounts for
failure of the stack Gram matrix to commute with the input square root.
The residual vanishes in the commuting case.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

open Resolvent
open scoped MatrixOrder
variable {I J K L B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (g : I → B) (X : Matrix I J ℂ) (Y : K → Matrix I L ℂ)

def partnerStack := stack (fun k => sectorChange g X (Y k))
def partnerGram := (partnerStack g X Y)ᴴ * partnerStack g X Y

theorem sector_energy (A : Matrix I L ℂ) :
    hs (sectorChange g X A * X) ≤ 144 * coinInfo (gram X) (gram A) := by
  let U := fullChange X A
  let V := sectorChange g X A
  have he : V * X = U * X - (U - V) * X := by rw [Matrix.sub_mul, sub_sub_cancel]
  have h := single_partner g X A
  have hd : coinLoss g (gram X) (gram A) ≤ coinInfo (gram X) (gram A) :=
    sub_le_self _ (coinInfo_nonneg (pinch_pos g (gram_pos X)) (pinch_pos g (gram_pos A)))
  change hs (V * X) ≤ _
  rw [he]
  apply (Resolvent.hs_sub_le _ _).trans
  unfold U V
  linarith only [h.2.2.1, h.2.2.2,hd]

def PartnerBound (T δ : ℝ) : Prop :=
  ∃ (X' : Matrix I J ℂ) (W : K → Matrix I J ℂ) (Z : K → Matrix I I ℂ),
    (∃ R : Matrix J J ℂ, X' = X * R) ∧
    (∀ k, ∃ R : Matrix L J ℂ, X' + W k = Y k * R) ∧
    (∀ k, pinch g (Z k) = Z k) ∧ LeftCap Z T ∧
    T * hs (X - X') ≤ 144 * ∑ k, coinInfo (gram X) (gram (Y k)) ∧
    (∑ k, hs (W k)) ≤ 36 * ∑ k, coinInfo (gram X) (gram (Y k)) ∧
    (∑ k, hs (W k - Z k * X)) ≤ 8 * δ + 72 * ∑ k, coinLoss g (gram X) (gram (Y k))

set_option maxHeartbeats 900000 in
theorem simultaneous_residual {T : ℝ} (ht : 0 < T) (E : Matrix (K × I) I ℂ)
    (he : let H := partnerGram g X Y
          let C := CFC.sqrt (gram X)
          let G := partnerStack g X Y
          H * C - C * H = Gᴴ * E - Eᴴ * G) :
    PartnerBound g X Y T (hs E) := by
  let G := partnerStack g X Y
  let H := partnerGram g X Y
  let U := fun k => fullChange X (Y k)
  let V := fun k => sectorChange g X (Y k)
  let C := CFC.sqrt (gram X)
  have hh : Hᴴ = H := (posSemidef_conjTranspose_mul_self G).isHermitian.eq
  have hg : H + Hᴴ = (2:ℝ) • (Gᴴ * G) := by rw [hh, two_smul]; rfl
  have he' : H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G := by rw [hh]; exact he
  have hc (k) : ∃ D : Matrix L I ℂ, (1 + U k) * C = Y k * D := by
    obtain ⟨D,hd⟩ := (single_partner g X (Y k)).2.1
    exact ⟨D * C, by rw [← Matrix.mul_assoc, ← hd]⟩
  have hp (k) : pinch g (V k) = V k := (single_partner g X (Y k)).1
  have hm (x) : ∑ k, mass (V k *ᵥ x) ≤ 1 * mass (G *ᵥ x) := by rw [one_mul, ← stack_mass]; exact le_rfl
  have hb := resolvent_bounds ht hg
  have hf := hb.pinch_fixed g (pinch_stack_gram g V hp)
  obtain ⟨X', W, hx,hw,hcap,hi,hmass,herr⟩ :=
    partner_of_inverse (E := E) X Y U V ht hg rfl he' zero_le_one hm hc
  refine ⟨X', W, fun k => V k * (1 + T⁻¹ • H)⁻¹, hx, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [pinch_left g (hp k), hf]
  · rwa [one_mul] at hcap
  · apply hi.trans
    rw [hs_mul_sqrt_gram, mul_sum]
    change hs (stack V * X) ≤ _
    rw [stack_hs]
    exact sum_le_sum fun k _ => sector_energy g X (Y k)
  · apply hmass.trans
    rw [mul_sum]
    exact sum_le_sum fun k _ => by
      rw [hs_mul_sqrt_gram]
      exact (single_partner g X (Y k)).2.2.1
  · apply herr.trans
    rw [mul_one, mul_sum, mul_sum]
    apply add_le_add le_rfl
    refine sum_le_sum fun k _ => ?_
    rw [← Matrix.sub_mul, hs_mul_sqrt_gram]
    have hs : Collision.CubeRoot.hs ((V k - U k) * X) =
        Collision.CubeRoot.hs ((U k - V k) * X) := by
      rw [← neg_sub (U k) (V k), Matrix.neg_mul]
      simp only [Collision.CubeRoot.hs, mass, Matrix.neg_apply, norm_neg]
    rw [hs]
    unfold U V
    linarith only [(single_partner g X (Y k)).2.2.2]

theorem simultaneous_commuting {T : ℝ} (ht : 0 < T)
    (he : Commute (partnerGram g X Y) (CFC.sqrt (gram X))) :
    PartnerBound g X Y T 0 := by
  have h := simultaneous_residual g X Y ht 0 (by
    dsimp only
    rw [he.eq, sub_self, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self])
  simpa [hs,mass] using h

end
end Collision.CubeRoot.LocalFit
