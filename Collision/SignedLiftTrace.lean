module

public import Collision.SignedLift
public import Collision.SignedParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Real spectral coordinates of the signed exponential moment. The dimension
factor counts real basis vectors and therefore costs one extra bit when applied
to a complex register. -/
@[expose] public section
namespace Collision.SignedLift
open Finset TraceMoment
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E J Ω ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] [Fintype Ω] [Fintype ι]

/-- Apply the signed map on each oracle summand, over the real scalar field. -/
def action [FiniteDimensional ℝ E] (C : Ω → E →L[ℝ] E) : Field Ω E →L[ℝ] Field Ω E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun w => C w (x w))
    map_add' := by intro x y; ext w; simp [PiLp.add_apply]
    map_smul' := by intro c x; ext w; simp [PiLp.smul_apply] }

private def flow (e : OrthonormalBasis J ℝ E) (a : J → ℝ) (t : ℝ) (x : E) : E :=
  ∑ j, (Real.exp (t * a j) * ⟪e j, x⟫) • e j

private theorem flow_zero (e : OrthonormalBasis J ℝ E) (a : J → ℝ) (x : E) :
    flow e a 0 x = x := by simp [flow, e.sum_repr']

private theorem flow_hasDerivAt (e : OrthonormalBasis J ℝ E) (a : J → ℝ)
    (C : E →L[ℝ] E) (he : ∀ j, C (e j) = a j • e j)
    (x : E) {u : ℝ → ℝ} {s c : ℝ} (hu : HasDerivAt u c s) :
    HasDerivAt (fun t => flow e a (u t) x) (c • C (flow e a (u s) x)) s := by
  unfold flow
  rw [map_sum, Finset.smul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  apply ((((hu.mul_const (a j)).exp).mul_const ⟪e j, x⟫).smul_const (e j)).congr_deriv
  rw [map_smul, he, smul_smul, smul_smul]
  congr 1
  ring

private theorem flow_large (e : OrthonormalBasis J ℝ E) (a : J → ℝ)
    (t : ℝ) (i : J) (u : OrthonormalBasis J ℝ E) :
    Real.exp (2*t*a i) ≤ ∑ j, ‖flow e a t (u j)‖ ^ 2 := by
  classical
  calc
    _ = ∑ j, (Real.exp (t * a i) * ⟪e i, u j⟫) ^ 2 := by
      simp_rw [mul_pow, ← mul_sum]
      have h := u.sum_sq_norm_inner_left (e i)
      simp only [Real.norm_eq_abs, sq_abs, e.norm_eq_one, one_pow] at h
      rw [h, mul_one, sq, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_inner_le_norm (𝕜 := ℝ) (e i) (flow e a t (u j))) 2
      rw [e.norm_eq_one, one_mul, Real.norm_eq_abs, sq_abs] at h
      simpa only [flow, inner_sum, real_inner_smul_right, e.inner_eq_ite, mul_ite,
        mul_zero, mul_one, sum_ite_eq, mem_univ, ite_true] using h

private theorem spectral_upper (x : E) (e : OrthonormalBasis J ℝ E) (a : J → ℝ)
    (C : E →L[ℝ] E) (he : ∀ j, C (e j) = a j • e j)
    (i : J) (hi : ∀ j, a j ≤ a i) :
    ⟪C x, x⟫ ≤ a i * ‖x‖^2 := by
  conv_lhs => lhs; arg 2; rw [← e.sum_repr' x]
  simp only [map_sum, map_smul, he, sum_inner, real_inner_smul_left]
  rw [← e.sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right (hi j) (sq_nonneg ⟪e j, x⟫)]

variable [FiniteDimensional ℝ E]

private theorem trajectory (C : Ω → E →L[ℝ] E)
    (e : Ω → OrthonormalBasis J ℝ E) (a : Ω → J → ℝ)
    (he : ∀ w j, C w (e w j) = a w j • e w j)
    (x : E) {u : ℝ → ℝ} {s c : ℝ} (hu : HasDerivAt u c s) :
    HasDerivAt (fun t => WithLp.toLp 2 (fun w => flow (e w) (a w) (u t) x))
      (c • action C (WithLp.toLp 2 (fun w => flow (e w) (a w) (u s) x))) s := by
  have h : HasDerivAt (fun t w => flow (e w) (a w) (u t) x)
      (fun w => c • C w (flow (e w) (a w) (u s) x)) s :=
    hasDerivAt_pi.mpr fun w => flow_hasDerivAt (e w) (a w) (C w) (he w) x hu
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ω => E)).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt s h

private theorem action_symm (C : Ω → E →L[ℝ] E) (h : ∀ w, (C w).toLinearMap.IsSymmetric)
    (x y : Field Ω E) : ⟪action C x, y⟫ = ⟪x, action C y⟫ :=
  sum_congr rfl fun w _ => h w (x w) (y w)

variable [Nonempty Ω]

private theorem trace_column (C : Ω → E →L[ℝ] E) (hc : ∀ w, (C w).toLinearMap.IsSymmetric)
    (e : Ω → OrthonormalBasis J ℝ E) (a : Ω → J → ℝ)
    (he : ∀ w j, C w (e w j) = a w j • e w j)
    {P : Grading ι (Field Ω E)} (hband : P.Banded (action C))
    (h0 : ∀ i, P.level i ≠ 0 → ∀ x : E, P.part i (WithLp.toLp 2 (fun _ : Ω => x)) = 0)
    {b : ℝ} (hb : 0 < b) (hu : ∀ x, ⟪action C x, x⟫ ≤ (36/5) * (2*b*P.cost x))
    (hl : ∀ x, -(18 : ℝ) * (2*b*P.cost x + b/2 * ‖x‖^2) ≤ ⟪action C x, x⟫)
    {I : ℝ → ℝ} (hI : ∀ s, HasDerivAt I (1 / D s) s) (hI0 : I 0 = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : E) (hx : ‖x‖ = 1) :
    (𝔼 w, ‖flow (e w) (a w) (I γ / (2*b)) x‖^2) ≤ Real.exp (R I γ) := by
  let t (s : ℝ) := (I γ - I s)/(2*b)
  let f (s : ℝ) := WithLp.toLp 2 (fun w => flow (e w) (a w) (t s) x)
  have hf (s : ℝ) : HasDerivAt f ((-(1/D s)/(2*b)) • action C (f s)) s :=
    trajectory C e a he x (((hI s).const_sub (I γ)).div_const (2*b))
  have hγ' : f γ = WithLp.toLp 2 (fun _ : Ω => x) := by
    simp [f, t, flow_zero]
  have h := evolution (action C) (action_symm C hc) hband hb hu hl hI hI0 hγ hf
    (fun i hi => by rw [hγ']; exact h0 i hi x)
  rw [hγ', PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ω))]
  simpa [f, t, hI0, hx] using h


private theorem exp_average (u : Ω → ℝ) :
    Real.exp (𝔼 w, u w) ≤ 𝔼 w, Real.exp (u w) := by
  let m := 𝔼 w, u w
  have hp (w : Ω) : (u w - m + 1) * Real.exp m ≤ Real.exp (u w) := by
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    exact Real.add_one_le_exp _
  have h := expect_le_expect (s := univ) fun w _ => hp w
  rw [← expect_mul, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    Fintype.expect_const, show (𝔼 w, u w) - m = 0 by exact sub_self _, zero_add, one_mul] at h
  exact h

/-- The trace moment bounds any choice of a lower bound for the top Rayleigh
quotient of the signed matrix, even if that lower bound can be negative. -/
theorem trace_bound (C : Ω → E →L[ℝ] E) (hc : ∀ w, (C w).toLinearMap.IsSymmetric)
    (θ : Ω → ℝ) (hθ : ∀ w l, (∀ x, ⟪C w x, x⟫ ≤ l * ‖x‖^2) → θ w ≤ max l 0)
    {P : Grading ι (Field Ω E)} (hband : P.Banded (action C))
    (h0 : ∀ i, P.level i ≠ 0 → ∀ x : E, P.part i (WithLp.toLp 2 (fun _ : Ω => x)) = 0)
    {b : ℝ} (hb : 0 < b) (hu : ∀ x, ⟪action C x, x⟫ ≤ (36/5) * (2*b*P.cost x))
    (hl : ∀ x, -(18 : ℝ) * (2*b*P.cost x + b/2 * ‖x‖^2) ≤ ⟪action C x, x⟫)
    {I : ℝ → ℝ} (hI : ∀ s, HasDerivAt I (1 / D s) s) (hI0 : I 0 = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ I γ) [Nontrivial E] :
    Real.exp ((I γ / b) * 𝔼 w, θ w) ≤
    (Module.finrank ℝ E : ℝ) * Real.exp (R I γ) + 1 := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let : NeZero n := ⟨hn.ne'⟩
  let e (w : Ω) := (hc w).eigenvectorBasis (n := n) rfl
  let a (w : Ω) := (hc w).eigenvalues (n := n) rfl
  have he (w : Ω) (j : Fin n) : C w (e w j) = a w j • e w j :=
    (hc w).apply_eigenvectorBasis rfl j
  let u := stdOrthonormalBasis ℝ E
  let t := I γ / (2*b)
  have h (w : Ω) : Real.exp ((I γ / b) * θ w) ≤ (∑ j, ‖flow (e w) (a w) t (u j)‖ ^ 2) + 1 := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (a w) univ_nonempty
    have hmax := hθ w (a w i) fun x => spectral_upper x (e w) (a w) (C w) (he w)
      i (fun j => hi j (mem_univ _))
    rcases le_max_iff.mp hmax with hmax|hmax
    · apply le_add_of_le_of_nonneg _ zero_le_one
      refine le_trans (Real.exp_le_exp.mpr ?_) (flow_large (e w) (a w) t i u)
      rw [show 2*t = I γ / b by unfold t; field_simp]
      exact mul_le_mul_of_nonneg_left hmax (div_nonneg ht hb.le)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht hb.le) hmax))
  rw [mul_expect]
  apply (exp_average (fun w => I γ / b * θ w)).trans
  apply (expect_le_expect (s := univ) (fun w _ => h w)).trans
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  apply add_le_add_left
  have hs := sum_le_sum (s := univ) fun j _ =>
    trace_column C hc e a he hband h0 hb hu hl hI hI0 hγ (u j) (u.norm_eq_one _)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, n, t] using hs

/-- Scalar estimate at the verified endpoint. One extra bit of dimension is
allowed for taking real coordinates of the complex accessible register. -/
theorem signed_bound (C : Ω → E →L[ℝ] E) (hc : ∀ w, (C w).toLinearMap.IsSymmetric)
    (θ : Ω → ℝ) (hθ : ∀ w l, (∀ x, ⟪C w x, x⟫ ≤ l * ‖x‖^2) → θ w ≤ max l 0)
    {P : Grading ι (Field Ω E)} (hband : P.Banded (action C))
    (h0 : ∀ i, P.level i ≠ 0 → ∀ x : E, P.part i (WithLp.toLp 2 (fun _ : Ω => x)) = 0)
    {b : ℝ} (hb : 0 < b) (hu : ∀ x, ⟪action C x, x⟫ ≤ (36/5) * (2*b*P.cost x))
    (hl : ∀ x, -(18 : ℝ) * (2*b*P.cost x + b/2 * ‖x‖^2) ≤ ⟪action C x, x⟫)
    {S : ℕ} (hs : 164 ≤ S) (hd : Module.finrank ℝ E ≤ 2^(S+1)) [Nontrivial E] :
    (𝔼 w, θ w) ≤ 4.05 * b * S := by
  obtain ⟨γ,I,hγ,hI0,hI,ht,hR⟩ := Tradeoff.signed_parameters
  have h := trace_bound C hc θ hθ hband h0 hb hu hl hI hI0 hγ (by linarith)
  have hd' : (Module.finrank ℝ E : ℝ) ≤ Real.exp ((S+1) * Real.log 2) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast hd
  have hx := mul_le_mul hd' (Real.exp_le_exp.mpr (show R I γ ≤ 1.6 from hR))
    (Real.exp_pos _).le (Real.exp_pos _).le
  have he := h.trans (add_le_add hx (show 1 ≤ Real.exp (Real.log 2) by
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num))
  rw [← Real.exp_add] at he
  have hy : Real.exp (Real.log 2) ≤ Real.exp (((S:ℝ)+1)*Real.log 2 + 1.6) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  replace he := he.trans (add_le_add le_rfl hy)
  rw [← two_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  rw [← Real.exp_add, Real.exp_le_exp, Real.log_exp] at he
  have hS : 164 ≤ (S : ℝ) := by exact_mod_cast hs
  apply (mul_le_mul_iff_right₀ (div_pos (by linarith : 0 < I γ) hb)).mp
  rw [show (I γ / b) * (4.05 * b * S) = 4.05 * I γ * S by field_simp]
  exact he.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
      (by positivity : 0 ≤ (S:ℝ)+1), Real.log_two_lt_d9, hS, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) S)])

end
end Collision.SignedLift
