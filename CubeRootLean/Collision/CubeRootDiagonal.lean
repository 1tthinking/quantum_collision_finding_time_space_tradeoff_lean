module

public import Collision.CubeRootPartner
public import Collision.CubeRootLocalPinch
import Mathlib.Tactic

/-! # A common inverse in the commuting case

Stack the sector-preserving approximations and form their Gram matrix
`H`. If `H` commutes with the input square root then the second resolvent
identity has zero residual. Pinching fixes the inverse, so all adjusted
maps respect the original sectors.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset Resolvent
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I J K L M D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]

theorem Resolvent.stack_hs (V : K → Matrix I I ℂ) (C : Matrix I J ℂ) :
    hs (stack V * C) = ∑ k, hs (V k * C) := by
  rw [hs, Fintype.sum_prod_type]
  rfl

theorem Resolvent.stack_gram (V : K → Matrix I I ℂ) :
    (stack V)ᴴ * stack V = ∑ k, (V k)ᴴ * V k := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.conjTranspose_apply, stack, Matrix.of_apply]

variable [DecidableEq D]

/-- Each summand of the Gram matrix respects the query sectors. -/
theorem pinch_stack_gram (g : I → D) (V : K → Matrix I I ℂ) (hp : ∀ k, pinch g (V k) = V k) :
    pinch g ((stack V)ᴴ * stack V) = (stack V)ᴴ * stack V := by
  rw [stack_gram]
  ext i j
  by_cases h : g i = g j
  · simp [pinch,h]
  simp only [pinch, Matrix.of_apply, ite_eq_right h, Matrix.sum_apply]
  symm
  refine sum_eq_zero fun k _ => ?_
  rw [← hp k, Matrix.mul_apply]
  refine sum_eq_zero fun r _ => ?_
  by_cases e : g r = g i <;> simp [pinch, e, h]

variable [DecidableEq I]

theorem ResolventBounds.pinch_fixed {H B : Matrix I I ℂ} {G : Matrix J I ℂ} {T : ℝ}
    (hb : ResolventBounds H G T B) (g : I → D) (hh : pinch g H = H) : pinch g B = B := by
  have h1 : pinch g (1 : Matrix I I ℂ) = 1 := by
    ext i j
    by_cases he : i = j <;> simp [pinch, he, Matrix.one_apply]
  have ha : pinch g (1 + T⁻¹ • H) = 1 + T⁻¹ • H := by
    ext i j
    by_cases he : g i = g j
    · simp [pinch, he]
    have hij : i ≠ j := fun e => he (congrArg g e)
    have hz := congrArg (fun A : Matrix I I ℂ => A i j) hh
    simp [pinch, he] at hz
    simp [pinch, he, hij, Matrix.one_apply, ← hz]
  have he : (1 + T⁻¹ • H) * pinch g B = 1 := by
    rw [← LocalFit.pinch_left g ha, hb.right, h1]
  calc
    pinch g B = B * (1 + T⁻¹ • H) * pinch g B := by rw [hb.left, Matrix.one_mul]
    _ = B := by rw [Matrix.mul_assoc, he, Matrix.mul_one]

/-- The square root of the row Gram matrix may replace a rectangular
input in every Hilbert-Schmidt estimate involving left multiplication. -/
theorem hs_mul_sqrt_gram (A : Matrix J I ℂ) (X : Matrix I L ℂ) :
    hs (A * CFC.sqrt (X * Xᴴ)) = hs (A * X) := by
  have hc : (CFC.sqrt (X * Xᴴ))ᴴ = CFC.sqrt (X * Xᴴ) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [hs_trace, hs_trace, conjTranspose_mul, conjTranspose_mul, hc,
    ← Matrix.mul_assoc, Matrix.mul_assoc A (CFC.sqrt _),
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg]
  simp only [Matrix.mul_assoc]

/-- A single changed input serves every partner, with no commutator
error. The output costs are stated directly on the rectangular message. -/
theorem diagonal_partner (g : I → D) (X : Matrix I L ℂ) (Y : K → Matrix I M ℂ)
    (U V : K → Matrix I I ℂ) {T : ℝ} (ht : 0 < T)
    (hcomm : let H := (stack V)ᴴ * stack V
             let C := CFC.sqrt (X * Xᴴ)
             H * C = C * H)
    (hp : ∀ k, pinch g (V k) = V k)
    (hcol : ∀ k, ∃ R : Matrix M I ℂ, (1 + U k) * CFC.sqrt (X * Xᴴ) = Y k * R) :
    ∃ (X' : Matrix I L ℂ) (W : K → Matrix I L ℂ) (Z : K → Matrix I I ℂ),
      (∃ R : Matrix L L ℂ, X' = X * R) ∧
      (∀ k, ∃ R : Matrix M L ℂ, X' + W k = Y k * R) ∧
      (∀ k, pinch g (Z k) = Z k) ∧ LeftCap Z T ∧
      T * hs (X - X') ≤ ∑ k, hs (V k * X) ∧
      (∑ k, hs (W k)) ≤ ∑ k, hs (U k * X) ∧
      (∑ k, hs (W k - Z k * X)) ≤ 2 * ∑ k, hs ((U k - V k) * X) := by
  let G := stack V
  let H := Gᴴ * G
  let B := (1 + T⁻¹ • H)⁻¹
  let C := CFC.sqrt (X * Xᴴ)
  let Z := fun k => V k * B
  have hh : Hᴴ = H := (posSemidef_conjTranspose_mul_self G).isHermitian.eq
  have hg : H + Hᴴ = (2 : ℝ) • (Gᴴ * G) := by rw [hh, two_smul]
  have he : H * C - C * Hᴴ = Gᴴ * (0 : Matrix (K × I) I ℂ) - (0 : Matrix (K × I) I ℂ)ᴴ * G := by
    change H * C = C * H at hcomm
    rw [hh, hcomm, sub_self, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self]
  have hcap (x) : ∑ k, mass (V k *ᵥ x) ≤ 1 * mass (G *ᵥ x) := by
    rw [one_mul, ← stack_mass]
  have hb : ResolventBounds H G T B := resolvent_bounds ht hg
  have hb' := hb.pinch_fixed g (pinch_stack_gram g V hp)
  obtain ⟨X', W, hx, hw, hz, hi, hm, herr⟩ :=
    partner_of_inverse X Y U V ht hg rfl he zero_le_one hcap hcol
  refine ⟨X', W, Z, hx, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold Z
    rw [LocalFit.pinch_left g (hp k), hb']
  · rwa [one_mul] at hz
  · simpa only [G, stack_hs, hs_mul_sqrt_gram] using hi
  · simpa only [hs_mul_sqrt_gram] using hm
  · have h0 : hs (0 : Matrix (K × I) I ℂ) = 0 := by simp [hs, mass]
    have hdiff (k) : hs (V k * C - U k * C) = hs ((U k - V k) * X) := by
      rw [← Matrix.sub_mul, ← neg_sub (U k) (V k), Matrix.neg_mul]
      have hn (A : Matrix I I ℂ) : hs (-A) = hs A := by
        simp only [hs, mass, Matrix.neg_apply, norm_neg]
      rw [hn, hs_mul_sqrt_gram]
    change (∑ k, hs (W k - Z k * X)) ≤ 8 * 1 * hs (0 : Matrix (K × I) I ℂ) +
      2 * ∑ k, hs (V k * C - U k * C) at herr
    simpa only [hdiff, h0, mul_zero, zero_add] using herr

end
end Collision.CubeRoot
