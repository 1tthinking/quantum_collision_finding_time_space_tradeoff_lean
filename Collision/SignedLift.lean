module

public import Collision.TraceMoment
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A signed quadratic-form estimate for operators that increase the degree by
at most one band. The weights are evolved backwards, starting from the desired
exponential moment at zero and ending at a constant input vector. -/

@[expose] public section
namespace Collision.SignedLift
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal decomposition indexed by bands of nonnegative integral level. -/
structure Grading (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  level : ι → ℕ
  part : ι → E →L[ℝ] E
  total : ∀ x, ∑ i, part i x = x
  orth : ∀ i j, i ≠ j → ∀ x y, ⟪part i x, part j y⟫ = 0

variable (P : Grading ι E)

def Grading.cost (x : E) : ℝ := ∑ i, (P.level i : ℝ) * ‖P.part i x‖ ^ 2

def Grading.weight (w : ι → ℝ) (x : E) : E := ∑ i, w i • P.part i x

theorem Grading.pair (i : ι) (x y : E) :
    ⟪P.part i x, y⟫ = ⟪P.part i x, P.part i y⟫ := by
  conv_lhs => rhs; rw [← P.total y]
  rw [inner_sum, sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ hj => P.orth i j hj.symm x y

theorem Grading.part_weight (w : ι → ℝ) (x : E) (i : ι) :
    P.part i (P.weight w x) = w i • P.part i x := by
  apply ext_inner_left ℝ
  intro y
  rw [real_inner_comm _ y, P.pair, real_inner_comm, ← P.pair, weight, inner_sum]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [real_inner_smul_right, real_inner_smul_right]
    congr 1
    conv_rhs => rw [real_inner_comm, P.pair, real_inner_comm]
  · intro j _ hj
    rw [real_inner_smul_right, P.orth i j hj.symm, mul_zero]

theorem Grading.energy (x : E) : ‖x‖ ^ 2 = ∑ i, ‖P.part i x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [← P.total x]
  rw [sum_inner]
  exact sum_congr rfl fun i _ => by rw [P.pair, real_inner_self_eq_norm_sq]

private theorem sign_coef (s : ℝ) (m n : ℕ) (hm : m ≤ n+1) (hn : n ≤ m+1) :
    Real.exp (2 * m * s) + Real.exp (2 * n * s) =
    2 * (Real.cosh (s/2)^2 * (Real.exp (m*s) * Real.exp (n*s)) -
      Real.sinh (s/2)^2 * (((-1 : ℝ)^m * Real.exp (m*s)) * ((-1 : ℝ)^n * Real.exp (n*s)))) := by
  have eq (k : ℕ) : Real.exp (2 * k * s) = Real.exp (k*s)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have sqsign (k : ℕ) : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
  have hyp : Real.cosh (s/2)^2 + Real.sinh (s/2)^2 = (Real.exp s + Real.exp (-s))/2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cosh_eq]
  have step (k : ℕ) : Real.exp (((k+1 : ℕ) : ℝ)*s) = Real.exp (k*s) * Real.exp s := by
    push_cast; rw [add_mul, one_mul, Real.exp_add]
  rw [eq, eq]
  have eu : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rcases (show m = n ∨ m = n+1 ∨ n = m+1 by omega) with h|h|h
  · subst m
    linear_combination (2 * Real.exp (n*s)^2 * Real.sinh (s/2)^2) * sqsign n -
      (2 * Real.exp (n*s)^2) * Real.cosh_sq_sub_sinh_sq (s/2)
  · subst m
    rw [step, pow_succ]
    linear_combination
      -(Real.exp (n*s)^2) * eu -
      (2 * Real.exp (n*s)^2 * Real.exp s) * hyp -
      (2 * Real.exp (n*s)^2 * Real.exp s * Real.sinh (s/2)^2) * sqsign n
  · subst n
    rw [step, pow_succ]
    linear_combination
      -(Real.exp (m*s)^2) * eu -
      (2 * Real.exp (m*s)^2 * Real.exp s) * hyp -
      (2 * Real.exp (m*s)^2 * Real.exp s * Real.sinh (s/2)^2) * sqsign m

/-- Only the two adjacent bands can couple, in either direction. -/
def Grading.Banded (C : E →L[ℝ] E) : Prop :=
  ∀ i j, P.level i + 1 < P.level j → ∀ x y, ⟪C (P.part i x), P.part j y⟫ = 0

def Grading.w (s : ℝ) (i : ι) : ℝ := Real.exp (P.level i * s)
def Grading.jw (s : ℝ) (i : ι) : ℝ := (-1 : ℝ)^(P.level i) * P.w s i

variable {P} (C : E →L[ℝ] E)

private theorem weight_formula (P : Grading ι E) (c : ι → ℝ) (x : E) :
    ⟪C (P.weight c x), P.weight c x⟫ =
    ∑ i, ∑ j, c i * c j * ⟪C (P.part i x), P.part j x⟫ := by
  simp only [Grading.weight, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem conjugate (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (hb : P.Banded C)
    (x : E) (s : ℝ) :
    (∑ i, Real.exp (2 * P.level i * s) * ⟪P.part i x, C x⟫) =
    Real.cosh (s/2)^2 * ⟪C (P.weight (P.w s) x), P.weight (P.w s) x⟫ -
    Real.sinh (s/2)^2 * ⟪C (P.weight (P.jw s) x), P.weight (P.jw s) x⟫ := by
  let z i := Real.exp (2 * P.level i * s)
  let a i j := ⟪C (P.part i x), P.part j x⟫
  have he i : ⟪P.part i x, C x⟫ = ∑ j, a i j := by
    rw [← hC]
    conv_lhs => rhs; rw [← P.total x]
    rw [inner_sum]
  have ha i j : a i j = a j i := by unfold a; rw [hC, real_inner_comm]
  have hsum : (∑ i, ∑ j, z i * a i j) = ∑ i, ∑ j, z j * a i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ha j i]
  simp_rw [he, mul_sum]
  rw [weight_formula, weight_formula]
  apply (mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [two_mul (∑ i, ∑ j, _)]
  change (∑ i, ∑ j, z i * a i j) + _ = _
  nth_rw 1 [hsum]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change z j * a i j + z i * a i j =
    2 * (Real.cosh (s/2)^2 * (P.w s i * P.w s j * a i j) -
      Real.sinh (s/2)^2 * (P.jw s i * P.jw s j * a i j))
  by_cases hi : P.level i + 1 < P.level j
  · simp [a, hb i j hi]
  by_cases hj : P.level j + 1 < P.level i
  · rw [ha i j]; simp [a, hb j i hj]
  dsimp only [z, Grading.jw, Grading.w]
  linear_combination a i j * sign_coef s (P.level i) (P.level j) (by omega) (by omega)

def D (s : ℝ) : ℝ := (36/5) * Real.cosh (s/2)^2 + 18 * Real.sinh (s/2)^2

theorem D_pos (s : ℝ) : 0 < D s := by
  unfold D
  have := Real.cosh_pos (s/2)
  positivity

def Grading.F (P : Grading ι E) (s : ℝ) (x : E) : ℝ :=
  ∑ i, Real.exp (2 * P.level i * s) * ‖P.part i x‖ ^ 2

def Grading.K (P : Grading ι E) (s : ℝ) (x : E) : ℝ :=
  ∑ i, Real.exp (2 * P.level i * s) * (P.level i * ‖P.part i x‖ ^ 2)

def Grading.W (P : Grading ι E) (C : E →L[ℝ] E) (s : ℝ) (x : E) : ℝ :=
  ∑ i, Real.exp (2 * P.level i * s) * ⟪P.part i x, C x⟫

private theorem weight_sq (P : Grading ι E) (s : ℝ) (x : E)
    {c : ι → ℝ} (hc : ∀ i, c i ^ 2 = Real.exp (2 * P.level i * s)) (i : ι) :
    ‖P.part i (P.weight c x)‖ ^ 2 = Real.exp (2 * P.level i * s) * ‖P.part i x‖ ^ 2 := by
  rw [P.part_weight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc]

private theorem weight_K (P : Grading ι E) (s : ℝ) (x : E)
    {c : ι → ℝ} (hc : ∀ i, c i ^ 2 = Real.exp (2 * P.level i * s)) :
    P.cost (P.weight c x) = P.K s x := by
  unfold Grading.cost Grading.K
  exact sum_congr rfl fun i _ => by rw [weight_sq P s x hc i]; ring

theorem weighted_bound (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (hband : P.Banded C)
    {b : ℝ} (hu : ∀ x, ⟪C x, x⟫ ≤ (36/5) * (2*b*P.cost x))
    (hl : ∀ x, -(18 : ℝ) * (2*b*P.cost x + b/2 * ‖x‖^2) ≤ ⟪C x, x⟫)
    (s : ℝ) (x : E) :
    P.W C s x ≤ 2*b*D s*P.K s x + 9*b*Real.sinh (s/2)^2*P.F s x := by
  have hw i : P.w s i ^ 2 = Real.exp (2 * P.level i * s) := by
    unfold Grading.w
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hj i : P.jw s i ^ 2 = Real.exp (2 * P.level i * s) := by
    rw [Grading.jw, mul_pow, hw, ← pow_mul, mul_comm (P.level i), pow_mul]
    norm_num
  have h₁ := hu (P.weight (P.w s) x)
  have h₂ := hl (P.weight (P.jw s) x)
  rw [weight_K P s x hw] at h₁
  rw [weight_K P s x hj, P.energy, show (∑ i, ‖P.part i (P.weight (P.jw s) x)‖ ^ 2) =
    P.F s x from sum_congr rfl fun i _ => weight_sq P s x hj i] at h₂
  rw [Grading.W, conjugate C hC hband]
  unfold D
  linear_combination Real.cosh (s/2)^2 * h₁ + Real.sinh (s/2)^2 * h₂

variable (P) in
private theorem F_deriv {f : ℝ → E} {s c : ℝ} (hf : HasDerivAt f (c • C (f s)) s) :
    HasDerivAt (fun t => P.F t (f t)) (2*P.K s (f s) + 2*c*P.W C s (f s)) s := by
  unfold Grading.F Grading.K Grading.W
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h₁ := ((hasDerivAt_id' s).const_mul (2*(P.level i:ℝ))).exp
  have h₂ : HasDerivAt (fun t => P.part i (f t)) (P.part i (c • C (f s))) s :=
    (P.part i).hasFDerivAt.comp_hasDerivAt s hf
  apply (h₁.mul h₂.norm_sq).congr_deriv
  rw [map_smul, real_inner_smul_right, ← P.pair]
  ring

def R (I : ℝ → ℝ) (s : ℝ) : ℝ := 18 / (2 * (36/5 + 18)) * (s - (36/5) * I s)

private theorem R_deriv (I : ℝ → ℝ) (s : ℝ) (hI : HasDerivAt I (1 / D s) s) :
    HasDerivAt (fun t => Real.exp (R I t))
      (Real.exp (R I s) * (9 * Real.sinh (s/2)^2 / D s)) s := by
  unfold R
  apply ((((hasDerivAt_id' s).sub (hI.const_mul (36/5))).const_mul
    (18 / (2 * (36/5 + 18)))).exp).congr_deriv
  congr 1
  have hd := D_pos s
  field_simp
  unfold D
  rw [Real.cosh_sq]
  ring

/-- The backwards weighted flow. This statement uses only ordinary real
derivatives of the vector trajectory, with no differentiation under a trace. -/
theorem evolution (hC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (hband : P.Banded C)
    {b : ℝ} (hb : 0 < b) (hu : ∀ x, ⟪C x, x⟫ ≤ (36/5) * (2*b*P.cost x))
    (hl : ∀ x, -(18 : ℝ) * (2*b*P.cost x + b/2 * ‖x‖^2) ≤ ⟪C x, x⟫)
    {I : ℝ → ℝ} (hI : ∀ s, HasDerivAt I (1 / D s) s) (hI0 : I 0 = 0)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {f : ℝ → E} (hf : ∀ s, HasDerivAt f ((-(1 / D s) / (2*b)) • C (f s)) s)
    (h0 : ∀ i, P.level i ≠ 0 → P.part i (f γ) = 0) :
    ‖f 0‖ ^ 2 ≤ Real.exp (R I γ) * ‖f γ‖ ^ 2 := by
  let rate (s : ℝ) := 2*P.K s (f s) + 2*(-(1 / D s)/(2*b))*P.W C s (f s) +
    (9*Real.sinh (s/2)^2 / D s)*P.F s (f s)
  have hd (s : ℝ) : HasDerivAt (fun t => Real.exp (R I t) * P.F t (f t))
      (Real.exp (R I s) * rate s) s := by
    apply ((R_deriv I s (hI s)).mul (F_deriv P C (hf s))).congr_deriv
    dsimp only [rate]
    ring
  have hr (s : ℝ) : 0 ≤ rate s := by
    have hs := D_pos s
    apply (mul_le_mul_iff_right₀ (mul_pos hb hs)).mp
    dsimp only [rate]
    field_simp
    linarith only [weighted_bound C hC hband hu hl s (f s)]
  have hm := monotone_of_hasDerivAt_nonneg hd fun s => mul_nonneg (Real.exp_pos _).le (hr s)
  have he : P.F γ (f γ) = ‖f γ‖ ^ 2 := by
    unfold Grading.F
    rw [P.energy (f γ)]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : P.level i = 0
    · simp [hi]
    · simp [h0 i hi]
  have hz : P.F 0 (f 0) = ‖f 0‖ ^ 2 := by
    rw [P.energy (f 0)]
    simp [Grading.F]
  have h := hm hγ
  dsimp only at h
  rw [hz, he, show R I 0 = 0 by simp [R, hI0], Real.exp_zero, one_mul] at h
  exact h

end
end Collision.SignedLift
