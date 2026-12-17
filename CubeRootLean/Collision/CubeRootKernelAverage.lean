module

public import Collision.CubeRootKernelRecovery
public import Collision.CubeRootKernelWindow
public import Collision.CubeRootKernelFunctional
import Mathlib.Tactic

/-! # Projection of a kernel average into a finite set of features -/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Real MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {ι β : Type} [Fintype ι] [Fintype β]

private theorem K_form (x : ι → ℝ) (hx : ∀ i, 0 < x i) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, K (x i) (x j) * (c i * c j) := by
  refine K_positive_type x _ hx fun u => ?_
  apply (sq_nonneg (∑ i, u i * c i)).trans_eq
  rw [sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Adjoin one point to the Gram matrix and complete the square. -/
theorem K_eval (x : ι → ℝ) (hx : ∀ i, 0 < x i) (c : ι → ℝ)
    {y : ℝ} (hy : 0 < y) :
    (∑ i, c i * K y (x i)) ^ 2 ≤ ∑ i, ∑ j, K (x i) (x j) * (c i * c j) := by
  let z := ∑ i, c i * K y (x i)
  let xv : Option ι → ℝ := fun t => Option.elim t y x
  let cv : Option ι → ℝ := fun t => Option.elim t (-z) c
  have hp : ∀ i, 0 < xv i := by rintro (_|i); exact hy; exact hx i
  have h := K_form xv hp cv
  simp only [Fintype.sum_option, xv, cv, Option.elim_none, Option.elim_some, K_self, one_mul,
    Finset.sum_add_distrib] at h
  have hl : (∑ i, K y (x i) * (-z * c i)) = -z * z := by
    conv_rhs => rhs; unfold z
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hr : (∑ i, K (x i) y * (c i * -z)) = -z * z := by
    rw [← hl]
    exact sum_congr rfl fun i _ => by rw [K_symm (hx i) hy, mul_comm (c i)]
  change z^2 ≤ _
  linarith only [hl,hr,h]

theorem pair_combination (g : ι → β → ℝ) (c : ι → ℝ) :
    pair (∑ i, c i • g i) (∑ i, c i • g i) =
      ∑ i, ∑ j, pair (g i) (g j) * (c i * c j) := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The norm bound for the normalized integral is independent of the
number of spectral ratios or the dimension used to represent them. -/
theorem average_form (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (g : ι → β → ℝ) (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (a b : ℝ) {m : ℝ} (hm : 0 < m)
    (hi : ∀ i, IntervalIntegrable (fun t => K (exp t) (x i)) volume a b)
    (c : ι → ℝ) :
    |∑ i, c i * ((∫ t in a..b, K (exp t) (x i)) / m)| ^ 2 ≤
      (|b-a| / m) ^ 2 * pair (∑ i, c i • g i) (∑ i, c i • g i) := by
  let z := ∑ i, c i • g i
  let v (i : ι) (t : ℝ) := c i * K (exp t) (x i)
  have hv : ∀ i ∈ univ, IntervalIntegrable (v i) volume a b :=
    fun i _ => (hi i).const_mul _
  have hb (t : ℝ) : ‖∑ i, v i t‖ ≤ √(pair z z) := by
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (pair_self_nonneg z),
      sq_abs]
    unfold z
    simp only [pair_combination, hg]
    exact K_eval x hx c (exp_pos t)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (fun t _ => hb t)
  rw [intervalIntegral.integral_finsetSum hv, Real.norm_eq_abs] at he
  simp only [v, intervalIntegral.integral_const_mul] at he
  simp only [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos hm]
  apply (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hm.le)
    (div_le_div_of_nonneg_right he hm.le) 2).trans
  rw [div_pow, mul_pow, Real.sq_sqrt (pair_self_nonneg _), div_pow]
  change _ ≤ _ * pair z z
  exact le_of_eq (by ring)

/-- The continuum average is represented in the same finite feature
space, with squared norm at most (4 L exp(1))². -/
theorem window_vector (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (g : ι → β → ℝ) (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ u : β → ℝ, (∀ i, pair u (g i) = window L (x i)) ∧
      pair u u ≤ (4 * L * exp 1)^2 := by
  have hl := zero_lt_one.trans_le hL
  apply exists_functional g _ (by positivity)
  intro c
  have hp := windowMass_pos hL
  refine (average_form x hx g hg (-(2*L)) (2*L) hp
    (fun i => interval_K (hx i) _ _) c).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pair_self_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [show 2*L - -(2*L) = 4*L by ring, abs_of_pos (by positivity : 0 < 4*L)]
  have hw := windowMass_lower hL
  rw [Real.exp_neg] at hw
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ hp (Real.exp_pos _)).mpr hw) (by positivity)

variable {κ I L W D : Type} [Fintype κ] [Fintype I] [Fintype L] [Fintype W]
  [DecidableEq I] [DecidableEq D]

/-- Simultaneous correction extracted on a logarithmic window. The
operator cap is explicit and uniform over all positive spectral ratios.
Only the two spectral comparison errors remain on the last line. -/
theorem window_partner (d : I → D) (V : ι → Matrix (κ × I) I ℂ)
    (hv : ∀ a k i j, d i ≠ d j → V a (k,i) j = 0)
    {X : Matrix I L ℂ} {Y : κ → Matrix I W ℂ} {U : κ → Matrix I I ℂ}
    (hU : MidpointFamily X Y U) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    {M : Matrix (κ × I) (κ × I) ℂ} (hm : Mᴴ = M)
    {T l : ℝ} (ht : 0 < T) (hl : 1 ≤ l) :
    ∃ g f : ι → (Bool × ι) → ℝ, Mixed x g f ∧
      (∀ i j, pair (g i) (g j) = K (x i) (x j)) ∧
      (∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) ∧
      let C := CFC.sqrt (X * Xᴴ)
      let F := expand f V
      let E := F * C - expand (divided x f) (fun i => M * V i)
      let A := ∑ i, window l (x i) • V i
      let a := (4*l*exp 1)^2
      ∃ (X' : Matrix I L ℂ) (R : κ → Matrix I L ℂ) (Z : κ → Matrix I I ℂ),
        (∃ D : Matrix L L ℂ, X' = X * D) ∧
        (∀ k, ∃ D : Matrix W L ℂ, X' + R k = Y k * D) ∧
        (∀ k, pinch d (Z k) = Z k) ∧ LeftCap Z (a * T) ∧
        T * hs (X - X') ≤ hs (F * C) ∧
        (∑ k, hs (R k)) ≤ 4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
        (∑ k, hs (R k - Z k * X)) ≤
          8 * a * hs E + 2 * hs (A * C - Resolvent.stack U * C) := by
  obtain ⟨g,f,h,hg,hf,hp⟩ := kernel_partner d V hv hU x hx hm ht
  obtain ⟨u,hu,hb⟩ := window_vector x hx g hg hl
  obtain ⟨X',R,Z,hr,hd,hz,hcap,hi,hmass,herr⟩ := hp u
  refine ⟨g,f,h,hg,hf,?_⟩
  intro C F E A a
  refine ⟨X',R,Z,hr,hd,hz,?_,hi,hmass,herr.trans ?_⟩
  · intro z
    exact (hcap z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb ht.le) (Resolvent.mass_nonneg z))
  · have he : A = Resolvent.stack (recovered u (expand g V)) := by
      change A = recover u (expand g V)
      simp only [recover_expand, hu, A]
    rw [he, Resolvent.stack_mul, Resolvent.stack_mul, Resolvent.stack_error]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8))
      (show 0 ≤ hs E from sum_nonneg fun _ _ => Resolvent.mass_nonneg _)) le_rfl

end
end Collision.CubeRoot.Kernel
