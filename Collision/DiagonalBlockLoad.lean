module

public import Collision.DiagonalBlockDegree
public import Collision.DiagonalDilation
public import Collision.ReturnLift

/-! # From costs on the prefix to the accessible operator norm -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators ComplexOrder
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b t : ℕ}

theorem diag_quad_le (T : Register Q →L[ℂ] Register Q) (v : Register Q) :
    (inner ℂ (T v) v).re ≤ ‖T‖ * ‖v‖^2 := calc
  _ ≤ ‖inner ℂ (T v) v‖ := Complex.re_le_norm _
  _ ≤ ‖T v‖ * ‖v‖ := norm_inner_le_norm _ _
  _ ≤ _ := by rw [sq, ← mul_assoc]; gcongr; exact T.le_opNorm v

open ContinuousLinearMap Metric in
theorem choose_diag_max [Nonempty Q] (A : Register Q →L[ℂ] Register Q) (hp : A.IsPositive) :
    ∃ v : Register Q, ‖v‖ = 1 ∧ (inner ℂ (A v) v).re = ‖A‖ := by
  have hne : (sphere (0 : Register Q) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v,hv,hmax⟩ := (isCompact_sphere (0 : Register Q) 1).exists_isMaxOn hne
    A.reApplyInnerSelf_continuous.continuousOn
  have hv' : ‖v‖ = 1 := by simpa using hv
  refine ⟨v, hv', le_antisymm (by simpa [hv'] using diag_quad_le A v) ?_⟩
  rw [norm_eq_iSup_rayleighQuotient _ hp.isSymmetric]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hp.re_inner_nonneg_left v
  have hpos := pow_pos (norm_pos_iff.mpr hx) 2
  rw [abs_of_nonneg (show 0 ≤ A.rayleighQuotient x from
    div_nonneg (hp.re_inner_nonneg_left _) hpos.le)]
  have hm : A.rayleighQuotient x ∈ A.rayleighQuotient '' ({0}ᶜ : Set (Register Q)) :=
    ⟨x,hx,rfl⟩
  rw [A.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one] at hm
  obtain ⟨w,hw,he⟩ := hm
  rw [← he, rayleighQuotient, show ‖w‖ = 1 by simpa using hw, one_pow, div_one]
  exact hmax hw

variable [Fintype X] [Fintype Y]

theorem diagA_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (hinit : ∑ k, mass (init k) ≤ 1) (hb : 0 < b) :
    L.diagA D init ≤ 4*(b:ℝ)^2 * 𝔼 H, ‖D.diagA1 H‖ := by
  unfold diagA
  rw [← expect_sum_comm, mul_expect]
  refine expect_le_expect fun H _ => ?_
  rw [sum_comm]
  have h (a : History B t) :
      (∑ p : AddressPair X, ∑ e,
        mass (D.diagAfter (L.run init H a) H p (H p.left) e)) ≤
      4*(b:ℝ)^2 * (‖D.diagA1 H‖ * mass (L.run init H a)) := by
    let v : Register Q := WithLp.toLp 2 (L.run init H a)
    have hv := diag_quad_le (D.diagA1 H) v
    rw [D.diagA1_quad, PiLp.norm_sq_eq_of_L2, div_le_iff₀' (by positivity)] at hv
    exact hv
  apply (sum_le_sum fun a _ => h a).trans
  rw [← mul_sum, ← mul_sum]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) ((L.run_mass_le init H).trans hinit)

variable [Nonempty Y] [DecidableEq B]

theorem diagSingle_quad (D : Circuit X Y Q B b) (κ : B) (H : X → Y) (v : Register Q) :
    (inner ℂ (D.singleEffect κ H v) v).re =
      𝔼 z, ∑ i, ∑ e, mass (D.diagDelta v.ofLp H i z e) := by
  rw [singleEffect_quadratic, expect_sum_comm]
  simp only [← deltaOp_mass, delta_norm_segment, diagDelta]

theorem diagLoad_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hinit : ∑ k, mass (init k) ≤ 1) :
    L.diagLoad D init ≤ 𝔼 H, ‖D.singleEffect κ H‖ := by
  refine expect_le_expect fun H _ => ?_
  have h (a : History B t) :
      (𝔼 z, ∑ i, ∑ e, mass (D.diagDelta (L.run init H a) H i z e)) ≤
      ‖D.singleEffect κ H‖ * mass (L.run init H a) := by
    let v : Register Q := WithLp.toLp 2 (L.run init H a)
    have hv := diag_quad_le (D.singleEffect κ H) v
    rw [D.diagSingle_quad, PiLp.norm_sq_eq_of_L2] at hv
    exact hv
  have he := sum_le_sum (s := univ) fun a _ => h a
  rw [← expect_sum_comm, ← mul_sum] at he
  simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset (History B t)))]
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _) ((L.run_mass_le init H).trans hinit))

end
end Collision.Circuit
