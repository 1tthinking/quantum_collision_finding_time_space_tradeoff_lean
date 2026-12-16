module
public import Collision.SharpHiddenGrowth
import Mathlib.Tactic

/-! The maximum replacement-label moment is attained by a pure state.
The columns of a square root of a density matrix give a finite mixture. -/

@[expose] public section
namespace Collision.Circuit
open Finset HiddenDatabase Metric
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section

variable {d : ℕ}
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private theorem pure_decomposition (σ : M d) (hp : 0 ≤ σ) (ht : σ.trace.re = 1)
    (e : Register (Fin d)) (he : ‖e‖ = 1) :
    ∃ (w : Fin d → ℝ) (v : Fin d → Register (Fin d)), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = 1 ∧ (∀ i, ‖v i‖ = 1) ∧ ∀ F : M d,
      (σ * F).trace.re = ∑ i, w i * (inner ℂ (F.toEuclideanLin (v i)) (v i)).re := by
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  let V := star W
  have heq : σ = V * star V := by simp [V,hW]
  let u (i : Fin d) : Register (Fin d) := WithLp.toLp 2 (fun j => V j i)
  have hsum (F : M d) :
      (σ * F).trace.re = ∑ i, (inner ℂ (F.toEuclideanLin (u i)) (u i)).re := by
    rw [heq, ← Matrix.trace_mul_cycle (star V) F V, Matrix.mul_assoc,
      Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (inner ℂ (F.toEuclideanLin (u i)) (u i)).re =
      (inner ℂ (u i) (F.toEuclideanLin (u i))).re from inner_re_symm (𝕜 := ℂ) _ _]
    apply congrArg Complex.re
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, dotProduct,
      Pi.star_apply, u, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec]
  let v (i : Fin d) := if u i = 0 then e else ((‖u i‖ : ℂ)⁻¹) • u i
  refine ⟨fun i => ‖u i‖^2,v,fun i => sq_nonneg _,?_,?_,?_⟩
  · have h := hsum 1
    rw [Matrix.mul_one,ht] at h
    refine (sum_congr rfl (fun i _ => ?_)).trans h.symm
    rw [Matrix.toEuclideanLin_one,LinearMap.id_apply]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  · intro i
    by_cases h : u i = 0
    · simp [v,h,he]
    simp [v,h,norm_smul]
  · intro F
    rw [hsum]
    refine sum_congr rfl fun i _ => ?_
    have h : u i = (↑‖u i‖ : ℂ) • v i := by
      by_cases hi : u i = 0
      · simp [hi]
      · simp only [v, ite_eq_right hi]
        rw [smul_inv_smul₀ (by simp [hi] : (‖u i‖ : ℂ) ≠ 0)]
    conv_lhs => rw [h,map_smul,inner_smul_left,inner_smul_right]
    simp [Complex.mul_re, sq, mul_assoc]

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {b : ℕ} [Nonempty (Fin d)]

theorem attainMoment (D : Circuit X Y (Fin d) B b) (κ : B) (G : X → Y) :
    ∃ v : Register (Fin d), ‖v‖ = 1 ∧ TestMoment (D.labelEffect κ G)
      (Real.sqrt (𝔼 y, (‖D.labelMap κ G y v‖^2)^2)) := by
  let f (y : Y) (v : Register (Fin d)) := ‖D.labelMap κ G y v‖^2
  let F (v : Register (Fin d)) := ∑ y, f y v ^ 2
  have hn : (sphere (0 : Register (Fin d)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0 : Register (Fin d)) 1).exists_isMaxOn hn
    (show Continuous F by unfold F f; fun_prop).continuousOn
  have hv' : ‖v‖ = 1 := by simpa using hv
  refine ⟨v,hv',?_⟩
  intro σ hp ht
  obtain ⟨w,u,hw,h1,hu,hs⟩ := pure_decomposition σ hp ht v hv'
  have ha (y : Y) : (σ * D.labelEffect κ G y).trace.re ^ 2 ≤
      ∑ i, w i * f y (u i) ^ 2 := by
    rw [hs]
    simp_rw [← D.labelEffect_quad]
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun i => w i * f y (u i)) (f := w) (g := fun i => w i * f y (u i)^2)
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
    rwa [h1, one_mul] at h
  refine (sum_le_sum (fun y _ => ha y)).trans ?_
  rw [sum_comm, Fintype.expect_eq_sum_div_card, Real.sq_sqrt (by positivity),
    mul_div_cancel₀ _ (by positivity : (Fintype.card Y:ℝ) ≠ 0)]
  simp_rw [← mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (show F (u i) ≤ F v from hm (by simpa using hu i)) (hw i)
  rwa [← sum_mul,h1,one_mul] at h

end
end Collision.Circuit

