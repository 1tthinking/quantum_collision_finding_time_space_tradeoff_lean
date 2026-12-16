module

public import Collision.DiagonalBlockLoad
public import Collision.DiagonalBlockRefresh
public import Collision.SharpHiddenProbe
public import Collision.ScalarDerivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Expected norm of the unweighted load (P4)
Test each table on a maximizing input of its single-cell effect. Uniform
refresh of the completed segment gains at most the degree exponential
in squared norm for each fixed basis input. -/
@[expose] public section
namespace Collision
open Function Finset
open scoped BigOperators ComplexConjugate
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] {b : ℕ}

namespace HiddenLift
open Circuit
variable [DecidableEq Y]

private theorem fixed_input (D : Circuit X Y Q B b) (v : Register Q) (hv : ‖v‖ = 1) (z : ℂ) :
    (𝔼 G, ‖transformed D v.ofLp (fun _ => 1) z G‖^2) ≤ Real.exp (2*b*max z.re 0) := by
  let F (e : Outcomes (B ⊕ Bool) b × (Q ⊕ Q)) (H : X → Y) :=
    D.dilated.runSegment (live v.ofLp) H e.1 e.2
  have hd (e) : F e ∈ Degree.atMost X Y ℂ b :=
    Degree.postcompose (LinearMap.proj e.2) (D.dilated.segment_oneWord_degree oneWord_id _ e.1)
  have hu : (∑ e, Degree.energy (F e)) = 1 := by
    unfold Degree.energy
    rw [← expect_sum_comm]
    have hh (G : X → Y) : (∑ e, ‖F e G‖^2) = 1 := by
      rw [← one_pow 2, ← output_norm D v hv G, PiLp.norm_sq_eq_of_L2]
      rfl
    simp [hh]
  simp only [PiLp.norm_sq_eq_of_L2,transformed_apply,expect_sum_comm]
  apply (sum_le_sum fun e _ => uniform_refresh (hd e) z).trans
  rw [← mul_sum, hu, mul_one]

private theorem varying_input (D : Circuit X Y Q B b) (v : (X → Y) → Register Q)
    (hv : ∀ G, ‖v G‖ = 1) (z : ℂ) :
    (𝔼 G, ‖transformed D (v G).ofLp (fun _ => 1) z G‖^2) ≤
      Fintype.card Q * Real.exp (2*b*max z.re 0) := by
  classical
  apply (expect_le_expect fun G _ => transformed_bound D (v G) (hv G) (fun _ => 1) z G).trans
  rw [expect_sum_comm]
  have he (j : Q) : ‖(WithLp.toLp 2 (Pi.single j 1) : Register Q)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp
  apply (sum_le_sum (s := univ) fun j _ => fixed_input D _ (he j) z).trans
  simp

theorem uniform_probe (D : Circuit X Y Q B b) (v : (X → Y) → Register Q)
    (hv : ∀ G, ‖v G‖ = 1) (z : ℂ) :
    (𝔼 G, ‖refresh (fun _ => 1) z (fun H => (probe D (v G).ofLp G H : ℂ)) G‖^2) ≤
      Fintype.card Q * Real.exp (2*b*max z.re 0) := by
  apply (expect_le_expect fun G _ => probe_bound D (v G) (hv G) (fun _ => 1) z G).trans
  rw [← expect_div, expect_add_distrib]
  have h := varying_input D v hv (conj z)
  rw [Complex.conj_re] at h
  linarith only [h,varying_input D v hv z]

end HiddenLift
namespace Circuit
open HiddenLift

private theorem unweighted_exp {d S : ℕ} (hs : 164 ≤ S) (hd : d ≤ 2^S) (x : ℝ) :
    d * Real.exp (2*x) ≤ Real.exp (2*(0.353*S - 1 + x)) := by
  have hS : (164:ℝ) ≤ S := by exact_mod_cast hs
  rw [mul_add, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have he : (d : ℝ) ≤ 2^S := by exact_mod_cast hd
  refine he.trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  linarith only [hS, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) S)]

variable [Nonempty Q] [DecidableEq B]

theorem diagLoad_budget (D : Circuit X Y Q B b) (κ : B) {S : ℕ} (hs : 164 ≤ S)
    (hd : Fintype.card Q ≤ 2^S) :
    (𝔼 H, ‖D.singleEffect κ H‖) ≤ 0.9 * b * (S:ℝ) := by
  classical
  choose v hv hmax using fun G => choose_diag_max (D.singleEffect κ G)
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)
  by_cases hb : b = 0
  · subst b
    cases D
    simp only [← hmax,diagSingle_quad,diagDelta,runSegment,sub_self]
    simp [mass]
  let μ (_ : X → Y) := (Fintype.card (X → Y) : ℝ)⁻¹
  let w (_ : Y) : ℝ := 1
  let f (G : X → Y) (z : ℂ) := refresh w z (fun H => (probe D (v G).ofLp G H : ℂ)) G
  have hw : 0 < 𝔼 y, w y := by simp [w]
  have he (g : (X → Y) → ℝ) : (∑ G, μ G * g G) = 𝔼 G, g G := by
    simp only [μ, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hp : ∑ G, μ G = 1 := by simpa using he (fun _ => 1)
  have hS : (164:ℝ) ≤ S := by exact_mod_cast hs
  have hL : 2 ≤ (0.353:ℝ)*S := by linarith
  have hr (G : X → Y) : ‖D.singleEffect κ G‖ ≤ 2 * (deriv (f G) 0).re := by
    rw [← hmax G,diagSingle_quad]
    refine le_trans ?_ (probe_deriv D κ (Nat.pos_of_ne_zero hb) (v G) (hv G) G w
      (fun _ => zero_le_one) hw)
    rw [mul_expect]
    refine expect_le_expect fun y _ => ?_
    rw [show w y = 1 from rfl,one_mul,labelMap_sq,mul_div_cancel₀ _ (by positivity)]
    simp only [delta_norm_segment,diagDelta,le_refl]
  have hg (z : ℂ) :
      (∑ G, μ G * ‖f G z‖^2) ≤ Real.exp (2 * (0.353*S-1+b*max z.re 0)) := by
    rw [he]
    apply (uniform_probe D v hv z).trans
    rw [mul_assoc 2 (b:ℝ)]
    exact unweighted_exp hs hd _
  rw [← he]
  apply (Tradeoff.unweighted_derivative μ (fun G => ‖D.singleEffect κ G‖) f
    (fun _ => by unfold μ; positivity) hp (fun _ => norm_nonneg _)
    (fun G => refresh_differentiable w _ G)
    (fun G => by simp [f, refresh_zero, probe_self D _ (hv G)]) hr
    (fun G => refresh_neg w (fun _ => zero_le_one) hw _ (probe_le D _ (hv G) G) G)
    hL (by positivity : (0:ℝ) < b) hg).trans
  rw [div_le_iff₀ Real.pi_pos]
  linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d4.le
    (by positivity : (0:ℝ) ≤ b*(S:ℝ)), (by positivity : (0:ℝ) ≤ b*(S:ℝ))]

end Circuit
end
end Collision
