module

public import Collision.CubeRootPartner
public import Collision.CubeRootConvex
import Mathlib.Tactic

/-! # From operators on square roots to rectangular messages

The input polar factor transfers all three estimates at once. The
partner polar factors certify that the adjusted messages are right
multiples of the original ones. The argument includes singular states.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I κ B L W : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq B] [Fintype L] [Fintype W]
  (s : I → B) (X : Matrix I L ℂ) (Y : κ → Matrix I W ℂ)

/-- A common adjusted message and a simultaneous approximation to
the partner corrections with loss factor `H`. -/
def PartnerFit (T H : ℝ) : Prop :=
  ∃ (X' : Matrix I L ℂ) (W' : κ → Matrix I L ℂ) (Z : κ → Matrix I I ℂ),
    (∃ D : Matrix L L ℂ, X' = X * D) ∧
    (∀ k, ∃ D : Matrix W L ℂ, X' + W' k = Y k * D) ∧
    (∀ k, pinch s (Z k) = Z k) ∧ LeftCap Z (H*T) ∧
    T * hs (X - X') ≤ 8 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
    (∑ k, hs (W' k)) ≤ 4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
    (∑ k, hs (W' k - Z k * X)) ≤ H * ((∑ k, coinLoss s (X * Xᴴ) (Y k * (Y k)ᴴ)) + 1)

theorem transfer (D : Matrix I I ℂ) (J Z : κ → Matrix I I ℂ)
    {T H : ℝ} (ht : 0 < T) (hz : ∀ k, pinch s (Z k) = Z k) (hcap : LeftCap Z (H*T))
    (hi : T * hs (CFC.sqrt (X * Xᴴ) - CFC.sqrt (X * Xᴴ) * D) ≤
      8 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ))
    (hmass : (∑ k, hs (CFC.sqrt (Y k * (Y k)ᴴ) * J k - CFC.sqrt (X * Xᴴ) * D)) ≤
      4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ))
    (herr : (∑ k, hs (CFC.sqrt (Y k * (Y k)ᴴ) * J k - CFC.sqrt (X * Xᴴ) * D -
      Z k * CFC.sqrt (X * Xᴴ))) ≤ H * ((∑ k, coinLoss s (X * Xᴴ) (Y k * (Y k)ᴴ)) + 1)) :
    PartnerFit s X Y T H := by
  let C := CFC.sqrt (X * Xᴴ)
  let A := fun k => CFC.sqrt (Y k * (Y k)ᴴ)
  obtain ⟨P,hx,hc,hp⟩ := polar_factor X
  change X = C * P at hx
  change C = X * Pᴴ at hc
  have contract (Q : Matrix I I ℂ) : hs (Q * P) ≤ hs Q := by
    simpa only [one_mul] using Resolvent.hs_right (A := P) (u := 1)
      (fun x => (hp x).trans_eq (one_mul _).symm) Q
  let W' := fun k => (A k * J k - C * D) * P
  refine ⟨C * D * P, W', Z, ⟨Pᴴ * D * P, ?_⟩, ?_, hz, hcap, ?_, ?_, ?_⟩
  · rw [hc, Matrix.mul_assoc X, Matrix.mul_assoc X]
  · intro k
    obtain ⟨Q, _, hq, _⟩ := polar_factor (Y k)
    change A k = Y k * Qᴴ at hq
    refine ⟨Qᴴ * J k * P, ?_⟩
    unfold W'
    rw [← Matrix.add_mul, add_sub_cancel, hq, Matrix.mul_assoc (Y k), Matrix.mul_assoc (Y k)]
  · conv_lhs => rw [hx, ← Matrix.sub_mul]
    exact (mul_le_mul_of_nonneg_left (contract _) ht.le).trans hi
  · exact le_trans (sum_le_sum fun k _ => contract (A k * J k - C * D)) hmass
  · refine le_trans (sum_le_sum fun k _ => ?_) herr
    change hs ((A k * J k - C * D) * P - Z k * X) ≤ hs (A k * J k - C * D - Z k * C)
    rw [hx, ← Matrix.mul_assoc (Z k), ← Matrix.sub_mul]
    exact contract _

end
end Collision.CubeRoot.Kernel
