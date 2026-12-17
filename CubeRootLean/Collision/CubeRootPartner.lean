module

public import Collision.CubeRootSupport
public import Collision.CubeRootResolvent
import Mathlib.Tactic

/-! # Transferring a simultaneous change to the message

This is the last paragraph of Lemma `late` in `Kewen/right.tex`. The same
adjusted input works for all partners. Each adjusted message is a right
multiple of the corresponding physical message. The three squared errors
are bounded here before averaging over labels, tables and masks.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J K L M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]

private theorem hs_contract_right {P : Matrix I L ℂ} (hp : ∀ x, mass (Pᴴ *ᵥ x) ≤ mass x)
    (A : Matrix J I ℂ) : hs (A * P) ≤ hs A := by
  simpa only [one_mul] using Resolvent.hs_right (A := P) (u := 1)
    (fun x => (hp x).trans_eq (one_mul _).symm) A

private theorem hs_reverse (A B : Matrix I L ℂ) : hs (A - B) = hs (B - A) := by
  rw [← neg_sub B A]
  simp only [hs, mass, Matrix.neg_apply, norm_neg]

variable [DecidableEq I] {T a : ℝ} {H B : Matrix I I ℂ} {G F E : Matrix J I ℂ}

/-- Block preservation follows from commutation with the sector projections. -/
theorem partner_commutes (hB : ResolventBounds H G T B) {P V : Matrix I I ℂ}
    (hH : H * P = P * H) (hV : V * P = P * V) :
    V * B * P = P * (V * B) := by
  rw [Matrix.mul_assoc, hB.commutes hH, ← Matrix.mul_assoc, hV, Matrix.mul_assoc]

/-- Apply the common inverse to a polar factor of X. The input and each
changed message may have different numbers of purifying columns. -/
theorem partner_of_inverse (X : Matrix I L ℂ) (Y : K → Matrix I M ℂ)
    (U V : K → Matrix I I ℂ)
    (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) (hF : H = Gᴴ * F)
    (hE : let C := CFC.sqrt (X * Xᴴ)
          H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G)
    (ha : 0 ≤ a) (havg : ∀ x, ∑ k, mass (V k *ᵥ x) ≤ a * mass (G *ᵥ x))
    (hcol : ∀ k, ∃ D : Matrix M I ℂ, (1 + U k) * CFC.sqrt (X * Xᴴ) = Y k * D) :
    let C := CFC.sqrt (X * Xᴴ)
    let B := (1 + T⁻¹ • H)⁻¹
    let Z := fun k => V k * B
    ∃ (X' : Matrix I L ℂ) (W : K → Matrix I L ℂ),
      (∃ R : Matrix L L ℂ, X' = X * R) ∧
      (∀ k, ∃ R : Matrix M L ℂ, X' + W k = Y k * R) ∧
      LeftCap Z (a*T) ∧
      T * hs (X - X') ≤ hs (F * C) ∧
      (∑ k, hs (W k)) ≤ ∑ k, hs (U k * C) ∧
      (∑ k, hs (W k - Z k * X)) ≤ 8 * a * hs E + 2 * ∑ k, hs (V k * C - U k * C) := by
  intro C B Z
  have hC : Cᴴ = C := (CFC.sqrt_nonneg _).isSelfAdjoint
  obtain ⟨P, hx, hc, hp⟩ := polar_factor X
  change X = C * P at hx
  change C = X * Pᴴ at hc
  obtain ⟨hB, hin, hcap, herr⟩ := simultaneous_partners (U := U) ht hG hF hE hC ha havg
  let X' := C * Bᴴ * P
  let W := fun k => U k * X'
  refine ⟨X', W, ⟨Pᴴ * Bᴴ * P, ?_⟩, ?_, hcap, ?_, ?_, ?_⟩
  · unfold X'
    rw [hc, Matrix.mul_assoc X, Matrix.mul_assoc X]
  · intro k
    obtain ⟨D, hd⟩ := hcol k
    change (1 + U k) * C = Y k * D at hd
    refine ⟨D * Bᴴ * P, ?_⟩
    change X' + U k * X' = Y k * _
    calc
      _ = (1 + U k) * X' := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = (1 + U k) * C * Bᴴ * P := by unfold X'; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hd]; simp only [Matrix.mul_assoc]
  · have he : X - X' = C * (1 - Bᴴ) * P := by
      rw [hx, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hs_contract_right hp _) ht.le).trans hin
  · refine sum_le_sum fun k _ => ?_
    have he : W k = U k * C * Bᴴ * P := by
      unfold W X'
      simp only [Matrix.mul_assoc]
    rw [he]
    apply (hs_contract_right hp _).trans
    exact hs_contract_right (P := Bᴴ) (fun x => by
      rw [conjTranspose_conjTranspose]; exact hB.contract x) _
  · refine le_trans (sum_le_sum fun k _ => ?_) herr
    have he : Z k * X - W k = (Z k * C - U k * C * Bᴴ) * P := by
      unfold W X'
      rw [hx, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [hs_reverse, he]
    exact hs_contract_right hp _

end
end Collision.CubeRoot
