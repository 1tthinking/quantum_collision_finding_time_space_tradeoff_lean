module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-! The compressed-operator argument of Lemma 4.3.
A positive quadratic form bounded on a degree subspace controls each power
whose whole trajectory stays in that subspace. -/

@[expose] public section
namespace Collision.TraceMoment
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap Submodule
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Orthogonally compress a map onto a finite dimensional subspace. -/
def compress (P : Submodule ℂ E) (K : E →L[ℂ] E) : P →L[ℂ] P :=
  P.orthogonalProjectionOnto.comp (K.comp P.subtypeL)

theorem norm_compress_le (P : Submodule ℂ E) (K : E →L[ℂ] E) (hK : K.IsPositive)
    {a : ℝ} (ha : 0 ≤ a) (hq : ∀ x ∈ P, (inner ℂ (K x) x).re ≤ a * ‖x‖ ^ 2) :
    ‖compress P K‖ ≤ a := by
  have hsym : (compress P K).IsSymmetric := by
    intro x y
    simpa [compress] using hK.inner_left_eq_inner_right (x : E) (y : E)
  rw [norm_eq_iSup_rayleighQuotient _ hsym]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx, ha]
  · have hn := hK.re_inner_nonneg_left (x : E)
    have h2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
    simp only [rayleighQuotient, reApplyInnerSelf_apply, compress, coe_comp,
      Function.comp_apply, Submodule.subtypeL_apply, inner_orthogonalProjectionOnto_eq_of_mem_right]
    rw [abs_of_nonneg (div_nonneg hn h2.le), div_le_iff₀ h2]
    exact hq x x.property

/-- Once all powers through order `m` lie in a given subspace, its quadratic-form
bound controls the last power. No invariance beyond order `m` is needed. -/
theorem power_bound (P : Submodule ℂ E) (K : E →L[ℂ] E) (hK : K.IsPositive)
    {a : ℝ} (ha : 0 ≤ a) (hq : ∀ x ∈ P, (inner ℂ (K x) x).re ≤ a * ‖x‖ ^ 2)
    (v : E) (m : ℕ) (hv : ∀ r ≤ m, (K ^ r) v ∈ P) : ‖(K ^ m) v‖ ≤ a ^ m * ‖v‖ := by
  have hc := norm_compress_le P K hK ha hq
  have step (r : ℕ) (hr : r < m) : ‖(K ^ (r+1)) v‖ ≤ a * ‖(K ^ r) v‖ := by
    let x : P := ⟨(K ^ r) v, hv r hr.le⟩
    have hx : K (x : E) ∈ P := by simpa [x, pow_succ', mul_apply_eq_comp] using hv (r+1) hr
    have heq : (compress P K x : E) = K (x : E) :=
      P.starProjection_eq_self_iff.mpr hx
    calc
      _ = ‖compress P K x‖ := by rw [← Submodule.norm_coe, heq]; simp [x, pow_succ']
      _ ≤ ‖compress P K‖ * ‖x‖ := (compress P K).le_opNorm x
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have aux : ∀ r ≤ m, ‖(K ^ r) v‖ ≤ a ^ r * ‖v‖ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      exact (step r hr).trans (by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (by omega)) ha)
  exact aux m le_rfl

/-- Entrywise degree growth is used only to show that the power trajectory stays
in the final cutoff subspace. -/
theorem degree_power_bound (D : ℕ → Submodule ℂ E) (hD : Monotone D)
    (K : E →L[ℂ] E) (hK : K.IsPositive) (d₀ : ℕ) (grows : ∀ d x, x ∈ D d → K x ∈ D (d+d₀))
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ x ∈ D (m*d₀), (inner ℂ (K x) x).re ≤ a * ‖x‖ ^ 2)
    (v : E) (hv : v ∈ D 0) : ‖(K ^ m) v‖ ≤ a ^ m * ‖v‖ := by
  apply power_bound _ _ hK ha hq
  have hdeg : ∀ r : ℕ, (K ^ r) v ∈ D (r*d₀) := by
    intro r
    induction r with
    | zero => simpa using hv
    | succ r ih => simpa [Nat.succ_mul, pow_succ'] using grows _ _ ih
  exact fun r hr => hD (Nat.mul_le_mul_right _ hr) (hdeg r)

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- Unnormalized finite direct sum over the oracle. Uniform averaging cancels the
same factor `card Ω` on both sides of the quadratic-form estimate. -/
abbrev Field (Ω E : Type*) := PiLp 2 (fun _ : Ω => E)

/-- Apply the effect of each fixed oracle on its own summand. -/
def fiberwise (K : Ω → E →L[ℂ] E) : Field Ω E →L[ℂ] Field Ω E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (fun w => K w (f w))
      map_add' := fun f g => by ext w; simp [PiLp.add_apply]
      map_smul' := fun c f => by ext w; simp [PiLp.smul_apply] }

private theorem fiberwise_positive (K : Ω → E →L[ℂ] E) (hK : ∀ w, (K w).IsPositive) :
    (fiberwise K).IsPositive := by
  constructor
  · intro f g
    exact Finset.sum_congr rfl fun w _ => (hK w).inner_left_eq_inner_right (f w) (g w)
  · intro f
    change 0 ≤ (∑ w, inner ℂ (K w (f w)) (f w)).re
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun w _ => (hK w).re_inner_nonneg_left _

private theorem fiberwise_pow (K : Ω → E →L[ℂ] E) (m : ℕ) (f : Field Ω E) (w : Ω) :
    ((fiberwise K ^ m) f) w = (K w ^ m) (f w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    exact congrArg (K w) ih

omit [FiniteDimensional ℂ E] in
/-- For a self-adjoint map, the trace of an even power is the sum of the squared
norms of the half-power applied to an orthonormal basis. -/
theorem trace_even (K : E →L[ℂ] E) (hK : K.IsPositive) (b : OrthonormalBasis J ℂ E) (m : ℕ) :
    (LinearMap.trace ℂ E ((K : E →ₗ[ℂ] E) ^ (2*m))).re = ∑ j, ‖(K ^ m) (b j)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [two_mul, pow_add, mul_apply_eq_comp,
    ← (hK.toLinearMap.isSymmetric.pow m) _ _, ← toLinearMap_pow]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((K ^ m) (b j))

/-- The finite-oracle trace estimate (4.5) from Lemma 4.3. `D d` represents the
oracle-dependent vectors of degree at most `d`. -/
theorem trace_moment [Nonempty Ω] (K : Ω → E →L[ℂ] E) (hK : ∀ w, (K w).IsPositive)
    (b : OrthonormalBasis J ℂ E) (D : ℕ → Submodule ℂ (Field Ω E)) (hD : Monotone D)
    (hc : ∀ j, WithLp.toLp 2 (fun _ : Ω => b j) ∈ D 0)
    (d₀ : ℕ) (grows : ∀ d x, x ∈ D d → fiberwise K x ∈ D (d+d₀))
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ x ∈ D (m*d₀), (inner ℂ (fiberwise K x) x).re ≤ a * ‖x‖ ^ 2) :
    (𝔼 w, (LinearMap.trace ℂ E (((K w) : E →ₗ[ℂ] E) ^ (2*m))).re) ≤
      (Fintype.card J : ℝ) * a ^ (2*m) := by
  have bound (j : J) : (𝔼 w, ‖(K w ^ m) (b j)‖ ^ 2) ≤ a ^ (2*m) := by
    let v : Field Ω E := WithLp.toLp 2 (fun _ => b j)
    have h := degree_power_bound D hD (fiberwise K) (fiberwise_positive K hK) d₀ grows
      m ha hq v (hc j)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
    simp only [fiberwise_pow, v, b.orthonormal.norm_eq_one,
      one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsq
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ω))]
    simpa [pow_mul, mul_comm 2 m] using hsq
  simp_rw [trace_even _ (hK _) b]
  rw [Finset.expect_sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)

omit [FiniteDimensional ℂ E] in
/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private theorem norm_le_column_norm (T : E →L[ℂ] E) (b : OrthonormalBasis J ℂ E) :
    ‖T‖ ≤ √(∑ j, ‖T (b j)‖ ^ 2) := by
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  calc
    ‖T x‖ ≤ ∑ j, ‖inner ℂ (b j) x‖ * ‖T (b j)‖ := by
      conv_lhs => rw [← b.sum_repr' x, map_sum]
      simpa only [map_smul, norm_smul] using
        (norm_sum_le Finset.univ fun j => T (inner ℂ (b j) x • b j))
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
      simpa only [b.sum_sq_norm_inner_right] using Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun j => ‖inner ℂ (b j) x‖) (fun j => ‖T (b j)‖)

/-- The largest eigenvalue raised to an even power is bounded by the trace. -/
theorem norm_pow_le_trace (K : E →L[ℂ] E) (hK : K.IsPositive)
    (b : OrthonormalBasis J ℂ E) {m : ℕ} (hm : 0 < m) :
    ‖K‖ ^ (2*m) ≤ (LinearMap.trace ℂ E ((K : E →ₗ[ℂ] E) ^ (2*m))).re := by
  let := FiniteDimensional.completeSpace ℂ E
  have hn := norm_le_column_norm (K ^ m) b
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    CFC.norm_pow ℝ K m hm.ne' hK.isSelfAdjoint] at hs
  rw [trace_even K hK b m]
  simpa only [mul_comm 2 m, pow_mul] using hs

/-- The dimension factor in the tail estimate is exactly the size of a register
basis. The moment order buys a factor of `2 ^ (2*m)` in the denominator. -/
theorem trace_tail (K : Ω → E →L[ℂ] E) (hK : ∀ w, (K w).IsPositive)
    (b : OrthonormalBasis J ℂ E) {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a)
    (bound : (𝔼 w, (LinearMap.trace ℂ E (((K w) : E →ₗ[ℂ] E) ^ (2*m))).re) ≤
      (Fintype.card J : ℝ) * a ^ (2*m)) :
    (𝔼 w, if 2*a < ‖K w‖ then (1 : ℝ) else 0) ≤ Fintype.card J / (2:ℝ) ^ (2*m) := by
  classical
  let x (w : Ω) := ‖K w‖ ^ (2*m)
  have hx : (𝔼 w, x w) ≤ Fintype.card J * a ^ (2*m) :=
    (Finset.expect_le_expect fun w _ => norm_pow_le_trace (K w) (hK w) b hm).trans bound
  rcases ha.eq_or_lt with rfl | ha
  · have hzero : (𝔼 w, x w) = 0 := le_antisymm (by simpa [hm.ne'] using hx)
      (Finset.expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    have he := (Fintype.expect_eq_zero_iff_of_nonneg (f := x)
      (fun w => pow_nonneg (norm_nonneg _) _)).mp hzero
    have hz (w : Ω) : ‖K w‖ = 0 := by
      have := congrFun he w
      simpa [x, hm.ne'] using this
    simp [hz]
    positivity
  · let p (w : Ω) := if 2*a < ‖K w‖ then (1:ℝ) else 0
    have hp (w) : p w * (2*a)^(2*m) ≤ x w := by
      unfold p x
      split_ifs with h
      · simpa using pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) h.le (2*m)
      · simp [pow_nonneg (norm_nonneg _) _]
    have h := (Finset.expect_le_expect (s := Finset.univ) (fun w _ => hp w)).trans hx
    rw [← Finset.expect_mul, mul_pow, ← mul_assoc] at h
    exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_iff_left₀ (pow_pos ha _)).mp h)

end
end Collision.TraceMoment
