module

public import Collision.DiagonalBlock

/-! # Accessible-register effects for the filtered suffix of a change -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators ComplexConjugate
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

private theorem first_add (D : Circuit X Y Q B b) (v w : Q → ℂ) (H : X → Y)
    (p : AddressPair X) (z : Y) (e : Outcomes B b) :
    D.diagFirst (v+w) H p z e = D.diagFirst v H p z e + D.diagFirst w H p z e := by
  induction D with
  | start => simp [diagFirst]
  | @step r D O K ih =>
    rcases e with ⟨e,k⟩
    have he : (D.avoid p.left).runSegment (v+w) H e =
        (D.avoid p.left).runSegment v H e + (D.avoid p.left).runSegment w H e :=
      map_add ((D.avoid p.left).diagSegMap H e) v w
    simp only [diagFirst, ih, he, ← map_add]
    apply congrArg (K.map k)
    funext q
    simp only [changed, shiftAt, Pi.add_apply, Pi.sub_apply]
    abel

private theorem first_smul (D : Circuit X Y Q B b) (c : ℂ) (v : Q → ℂ) (H : X → Y)
    (p : AddressPair X) (z : Y) (e : Outcomes B b) :
    D.diagFirst (c • v) H p z e = c • D.diagFirst v H p z e := by
  induction D with
  | start => simp [diagFirst]
  | @step r D O K ih =>
    rcases e with ⟨e,k⟩
    have he : (D.avoid p.left).runSegment (c • v) H e =
        c • (D.avoid p.left).runSegment v H e :=
      map_smul ((D.avoid p.left).diagSegMap H e) c v
    simp only [diagFirst, ih, he, ← map_smul]
    apply congrArg (K.map k)
    funext q
    simp only [changed, shiftAt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

def diagAfterMap (D : Circuit X Y Q B b) (H : X → Y) (p : AddressPair X) (z : Y) :
    Register Q →L[ℂ] Register (Outcomes B b × Q) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨e,k⟩ => D.diagAfter v.ofLp H p z e k
    map_add' v w := by
      ext ⟨e,k⟩
      simp only [diagAfter, ← diagDeltaMap_apply, WithLp.ofLp_add, first_add,
        map_add, PiLp.add_apply, Pi.sub_apply, Pi.add_apply]
      abel
    map_smul' c v := by
      ext ⟨e,k⟩
      simp only [diagAfter, ← diagDeltaMap_apply, WithLp.ofLp_smul, first_smul,
        map_smul, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, RingHom.id_apply, smul_sub] }

theorem diagAfterMap_sq (D : Circuit X Y Q B b) (H : X → Y) (p : AddressPair X) (z : Y)
    (v : Register Q) :
    ‖D.diagAfterMap H p z v‖^2 = ∑ e, mass (D.diagAfter v.ofLp H p z e) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

variable [Fintype X]

def diagA1 (D : Circuit X Y Q B b) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  Complex.ofReal ((4*(b:ℝ)^2)⁻¹) •
    ∑ p : AddressPair X, gram (D.diagAfterMap H p (H p.left))

theorem diagA1_positive (D : Circuit X Y Q B b) (H : X → Y) : (D.diagA1 H).IsPositive :=
  (ContinuousLinearMap.isPositive_sum _ (fun _ _ =>
    ContinuousLinearMap.isPositive_adjoint_comp_self _)).smul_of_nonneg (by
      exact_mod_cast (by positivity : (0:ℝ) ≤ (4*(b:ℝ)^2)⁻¹))

theorem diagA1_quad (D : Circuit X Y Q B b) (H : X → Y) (v : Register Q) :
    (inner ℂ (D.diagA1 H v) v).re =
      (∑ p : AddressPair X, ∑ e, mass (D.diagAfter v.ofLp H p (H p.left) e)) / (4*(b:ℝ)^2) := by
  simp only [diagA1, smul_apply, sum_apply, inner_smul_left, Complex.conj_ofReal, sum_inner,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    gram_quad, diagAfterMap_sq, div_eq_inv_mul]

variable [Fintype Y]

def diagA0 (D : Circuit X Y Q B b) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  Complex.ofReal ((4*(b:ℝ)^2)⁻¹) •
    (Complex.ofReal ((Fintype.card Y : ℝ)⁻¹) •
      ∑ p : AddressPair X, ∑ z : Y, gram (D.diagAfterMap (update H p.left z) p z))

theorem diagA0_positive (D : Circuit X Y Q B b) (H : X → Y) : (D.diagA0 H).IsPositive :=
  ((ContinuousLinearMap.isPositive_sum _ (fun _ _ => ContinuousLinearMap.isPositive_sum _ (fun _ _ =>
    ContinuousLinearMap.isPositive_adjoint_comp_self _))).smul_of_nonneg (by
      exact_mod_cast (by positivity : (0:ℝ) ≤ (Fintype.card Y : ℝ)⁻¹))).smul_of_nonneg
      (by exact_mod_cast (by positivity : (0:ℝ) ≤ (4*(b:ℝ)^2)⁻¹))

theorem diagA0_quad (D : Circuit X Y Q B b) (H : X → Y) (v : Register Q) :
    (inner ℂ (D.diagA0 H v) v).re =
      (∑ p : AddressPair X, 𝔼 z, ∑ e, mass (D.diagAfter v.ofLp (update H p.left z) p z e)) /
        (4*(b:ℝ)^2) := by
  simp only [diagA0, smul_apply, sum_apply, inner_smul_left, Complex.conj_ofReal, sum_inner,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    gram_quad, diagAfterMap_sq, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

end
end Collision.Circuit
