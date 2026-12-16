module

public import Collision.SharpHiddenCircuit
import Mathlib.Tactic

/-! # The hidden-input term of the collision tradeoff (H2)

The moment parameter can depend on both the mask and the revealed oracle.
Only its weighted average over each query is needed. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Function Matrix Finset PartialCompression QueryBound Circuit
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators Classical
noncomputable section

variable {X Y Q B Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [Fintype Ω] {d : ℕ} [Nonempty (Fin d)]

/-- The tilted second-moment estimate needed in (H1). The weights need not
sum to exactly δ, so skipped branches are allowed. -/
def TiltedMomentBound (p : Ω → ℝ) (ε : Ω → Database X Y → ℝ) (δ u : ℝ) : Prop :=
  ∀ q : Ω → (X → Y) → ℝ,
    (∀ ω H, 0 ≤ q ω H) → (∀ ω H, q ω H ≤ 1) →
    (∑ ω, p ω * (𝔼 H, q ω H)) ≤ δ →
    (∑ ω, p ω * (𝔼 H, q ω H * ε ω (labelEmbedding X Y H))) ≤ δ * u

omit [Fintype Y] [Nonempty Y] in
private theorem queryMassOne {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q)
    (init : B → Q → ℂ) (hi : ∑ b, mass (init b) ≤ 1) (H : X → Y) :
    hiddenQueryMass P O init univ H ≤ 1 := by
  apply le_trans _ ((P.run_mass_le init H).trans hi)
  refine sum_le_sum fun h _ => ?_
  have he := sectorDecomposition O (state P init h H)
  rw [Fintype.sum_option] at he
  have hn := sq_nonneg ‖addressSector O none (state P init h H)‖
  change _ ≤ ∑ q, ‖state P init h H q‖ ^ 2
  rw [← PiLp.norm_sq_eq_of_L2]
  linarith

private theorem tiltedAtQuery {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q)
    (init : B → Q → ℂ) (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ j, (∑ ω, if j ∈ U ω then p ω else 0) = δ)
    (ε : Ω → Database X Y → ℝ) (u : ℝ) (tilt : TiltedMomentBound p ε δ u) :
    (∑ ω, p ω * (∑ H, hiddenQueryMass P O init (U ω) H * ε ω (labelEmbedding X Y H))) ≤
      δ * u * Fintype.card (X → Y) := by
  let q := fun ω => hiddenQueryMass P O init (U ω)
  have h₀ (ω : Ω) (H : X → Y) : 0 ≤ q ω H :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₁ (ω : Ω) (H : X → Y) : q ω H ≤ 1 := by
    apply le_trans _ (queryMassOne P O init hi H)
    exact sum_le_sum fun h _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)
  have h₂ (H : X → Y) : (∑ ω, p ω * q ω H) ≤ δ := by
    let m (x : X) := ∑ h, ‖addressSector O (some x) (state P init h H)‖ ^ 2
    have he := maskedMass p (fun ω j => decide (j ∈ U ω)) δ (by simpa using marginal) m
    simp only [decide_eq_true_eq, sum_ite_mem, univ_inter] at he
    have hm (V : Finset X) : hiddenQueryMass P O init V H = ∑ x ∈ V, m x := sum_comm
    simp only [q, hm, he]
    rw [← hm]
    exact mul_le_of_le_one_right hδ (queryMassOne P O init hi H)
  have h₃ : (∑ ω, p ω * (𝔼 H, q ω H)) ≤ δ := by
    simp only [mul_expect, ← expect_sum_comm]
    exact (expect_le_expect fun H _ => h₂ H).trans_eq (Fintype.expect_const _)
  have h := tilt q h₀ h₁ h₃
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, ← sum_div] at h
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (X → Y))).mp h

/-- Summing the sharp physical drift over all prefix queries. -/
theorem sharpHiddenPrefixPotential {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then p ω else 0) = δ)
    (F : Ω → Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, F ω (update D x a) = F ω D)
    (h₀ : ∀ ω D x y, 0 ≤ F ω D x y) (h₁ : ∀ ω D x y, F ω D x y ≤ 1)
    {β : ℝ} (hb : 0 < β) (ε : Ω → Database X Y → ℝ) (he : ∀ ω D, 0 ≤ ε ω D)
    (hε : ∀ ω D j, j ∈ U ω → ∀ a, ε ω (update D j a) = ε ω D)
    (avg : ∀ ω D x, TestMoment (F ω D x) (ε ω D))
    {u : ℝ} (tilt : TiltedMomentBound p ε δ u) :
    (∑ ω, p ω * prefixPotential P init (U ω) (scaledTests β (F ω))) ≤
      (t:ℝ) * (2 * (Real.exp β - 1) * δ * u) * Fintype.card (X → Y) := by
  induction P with
  | start => simp [sharpPrefixStart]
  | @step t P O K ih =>
    have ht := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left
      (sharpPrefixStep P O K init (U ω) (F ω) (locality ω) (h₀ ω) (h₁ ω) hb
        (ε ω) (he ω) (hε ω) (avg ω)) (hp ω))
    apply ht.trans
    let cost (ω : Ω) := ∑ H, hiddenQueryMass P O init (U ω) H * ε ω (labelEmbedding X Y H)
    let c := 2 * (Real.exp β - 1)
    have hc : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hb.le))
    have hstep : c * (∑ ω, p ω * cost ω) ≤ c * (δ * u * Fintype.card (X → Y)) :=
      mul_le_mul_of_nonneg_left (tiltedAtQuery P O init hi p U δ hδ marginal ε u tilt) hc
    have hpull (ω : Ω) : p ω * (c * cost ω) = c * (p ω * cost ω) := by ring
    simp only [mul_add, sum_add_distrib]
    change _ + (∑ ω, p ω * (c * cost ω)) ≤ _
    simp only [hpull, ← mul_sum]
    apply (add_le_add ih hstep).trans_eq
    dsimp [c]
    push_cast
    ring

private theorem sharpEncodedMass {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (U : Finset X) :
    (∑ h, ∑ D, ‖encode U.toList (state P init h) D‖ ^ 2) ≤
      (Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b) := by
  simp only [encode, oracle_marginal]
  rw [sum_comm]
  calc _ ≤ ∑ _ : X → Y, ∑ b, mass (init b) := by
         exact sum_le_sum fun H _ => by
           simpa only [state, PiLp.norm_sq_eq_of_L2, mass, WithLp.ofLp_toLp] using P.run_mass_le init H
       _ = _ := by simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Nonempty (Fin d)] in
private theorem normScaledWeight (U : Finset X) (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (D : Database X Y) {β : ℝ} (hb : 0 < β) :
    ‖weight U (scaledTests β F D) D‖ = β * ‖weight U (F D) D‖ := by
  have eq : weight U (scaledTests β F D) D = β • weight U (F D) D := by
    rw [weight, weight, smul_sum]
    apply sum_congr rfl
    intro j _
    cases D j <;> simp [scaledTests]
  rw [eq, norm_smul, Real.norm_of_nonneg hb.le]

/-- Spectral-norm form of (H2), unnormalized over the ordinary oracle. -/
theorem sharpHiddenPrefixBound {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then p ω else 0) = δ)
    (F : Ω → Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, F ω (update D x a) = F ω D)
    (h₀ : ∀ ω D x y, 0 ≤ F ω D x y) (h₁ : ∀ ω D x y, F ω D x y ≤ 1)
    {β : ℝ} (hb : 0 < β) (ε : Ω → Database X Y → ℝ) (he : ∀ ω D, 0 ≤ ε ω D)
    (hε : ∀ ω D j, j ∈ U ω → ∀ a, ε ω (update D j a) = ε ω D)
    (avg : ∀ ω D x, TestMoment (F ω D x) (ε ω D))
    {u : ℝ} (tilt : TiltedMomentBound p ε δ u) :
    (∑ ω, p ω * ∑ h, ∑ D, ‖weight (U ω) (F ω D) D‖ * ‖encode (U ω).toList (state P init h) D‖ ^ 2) ≤
      (Real.log d / β + 2 * ((Real.exp β - 1) / β) * δ * t * u) * Fintype.card (X → Y) := by
  let n : ℝ := Fintype.card (X → Y)
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by
    have hd : 0 < d := by simpa using Fintype.card_pos (α := Fin d)
    exact_mod_cast Nat.succ_le_of_lt hd)
  let E (ω : Ω) := ∑ h, ∑ D, ‖weight (U ω) (F ω D) D‖ * ‖encode (U ω).toList (state P init h) D‖ ^ 2
  let M (ω : Ω) := prefixPotential P init (U ω) (scaledTests β (F ω))
  have bound (ω : Ω) : β * E ω ≤ Real.log d * n + M ω := by
    have q (D : Database X Y) : β * ‖weight (U ω) (F ω D) D‖ ≤
        Real.log d + matrixPotential (weight (U ω) (scaledTests β (F ω) D) D) := by
      rw [← normScaledWeight (U ω) (F ω) D hb]
      have hw : 0 ≤ weight (U ω) (scaledTests β (F ω) D) D :=
        weight_nonneg (U ω) (scaledTests β (F ω) D) (fun x y => smul_nonneg hb.le (h₀ ω D x y)) D
      simpa only [Fintype.card_fin] using norm_le_log_card_add_potential _ hw
    have hm : (∑ h, ∑ D, ‖encode (U ω).toList (state P init h) D‖ ^ 2) ≤ n := by
      apply (sharpEncodedMass P init (U ω)).trans
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hi
    dsimp [E]
    simp only [Finset.mul_sum, ← mul_assoc]
    calc _ ≤ ∑ h, ∑ D, (Real.log d + matrixPotential (weight (U ω) (scaledTests β (F ω) D) D)) *
             ‖encode (U ω).toList (state P init h) D‖ ^ 2 :=
           sum_le_sum fun h _ => sum_le_sum fun D _ => mul_le_mul_of_nonneg_right (q D) (sq_nonneg _)
         _ = Real.log d * (∑ h, ∑ D, ‖encode (U ω).toList (state P init h) D‖ ^ 2) + M ω := by
           simp only [M, prefixPotential, expectedPotential, add_mul, sum_add_distrib, Finset.mul_sum]
         _ ≤ _ := by gcongr
  have pot := sharpHiddenPrefixPotential P init hi p hp U δ hδ marginal F locality h₀ h₁ hb ε he hε avg tilt
  apply (mul_le_mul_iff_right₀ hb).mp
  calc β * (∑ ω, p ω * E ω) = ∑ ω, p ω * (β * E ω) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun ω _ => by ring
       _ ≤ ∑ ω, p ω * (Real.log d * n + M ω) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (bound ω) (hp ω)
       _ = Real.log d * n + ∑ ω, p ω * M ω := by
          simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
       _ ≤ Real.log d * n + (t:ℝ) * (2 * (Real.exp β - 1) * δ * u) * n := add_le_add_right pot _
       _ = _ := by dsimp [n]; field_simp

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Equation (H2) for the true centered component of an actual prefix.
All inputs in the expectation use the same ordinary oracle. -/
theorem sharpHiddenReadout {t : ℕ} (P : Circuit X Y (Fin d) B t) (init : B → Fin d → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ j, (∑ ω, if j ∈ U ω then p ω else 0) = δ)
    (A : Ω → Database X Y → Y → Register (Fin d) →L[ℂ] W)
    (F : Ω → Database X Y → Y → Matrix (Fin d) (Fin d) ℂ)
    (aLocal : ∀ ω j, j ∈ U ω → ∀ D a, A ω (update D j a) = A ω D)
    (fLocal : ∀ ω j, j ∈ U ω → ∀ D a, F ω (update D j a) = F ω D)
    (q : ∀ ω D y v, ‖A ω D y v‖^2 = (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F ω D y) v) v).re)
    (h₀ : ∀ ω D y, 0 ≤ F ω D y) (h₁ : ∀ ω D y, F ω D y ≤ 1)
    {β : ℝ} (hb : 0 < β) (ε : Ω → Database X Y → ℝ) (he : ∀ ω D, 0 ≤ ε ω D)
    (hε : ∀ ω D j, j ∈ U ω → ∀ a, ε ω (update D j a) = ε ω D)
    (avg : ∀ ω D, TestMoment (F ω D) (ε ω D))
    {u : ℝ} (tilt : TiltedMomentBound p ε δ u) :
    (∑ ω, p ω * ∑ j ∈ U ω, 𝔼 H, ∑ h, ‖A ω (labelEmbedding X Y H) (H j)
      (centered j (state P init h) H)‖^2) ≤
      Real.log d / β + 2 * ((Real.exp β - 1) / β) * δ * t * u := by
  have rb := sharpHiddenPrefixBound P init hi p hp hp1 U δ hδ marginal (fun ω D _ => F ω D)
    (fun ω D j hj z => congrArg (fun f => fun _ : X => f) (fLocal ω j hj D z))
    (fun ω D _ => h₀ ω D) (fun ω D _ => h₁ ω D) hb ε he hε (fun ω D _ => avg ω D) tilt
  have hn : (0:ℝ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
  simp only [expect_sum_comm, Fintype.expect_eq_sum_div_card, ← sum_div, ← mul_div_assoc]
  apply (div_le_iff₀ hn).mpr
  simp only [← mul_div_assoc] at rb
  apply le_trans _ rb
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
  rw [sum_comm]
  exact sum_le_sum fun h _ => centered_tests_le _ (A ω) (F ω) (aLocal ω) (q ω) (state P init h)

end
end Collision.HiddenDatabase
