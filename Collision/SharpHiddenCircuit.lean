module

public import Collision.SharpHiddenDatabase
import Mathlib.Tactic

/-! # Potential change for one physical query with a hidden set -/

@[expose] public section
namespace Collision.HiddenDatabase

open Function Matrix Finset PartialCompression QueryBound
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators Classical
noncomputable section

variable {X Y Q B Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [Fintype Ω] {d : ℕ} [Nonempty (Fin d)]

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] in
private theorem sharpSkip (O : Query X Y Q) (H : X → Y) (w : Wave Q) :
    addressSector O none (permute (O.perm H) w) = addressSector O none w := by
  ext q
  by_cases h : O.address q = none <;> simp [h, permute, Query.perm]

omit [Nonempty (Fin d)] [Nonempty Y] in
private theorem sharpDecompose (O : Query X Y Q) (U : Finset X)
    (W : Database X Y → Matrix (Fin d) (Fin d) ℂ) (v : (X → Y) → Wave Q) :
    (∑ i : Option X, expectedPotential W (encode U.toList (fun H => addressSector O i (v H)))) =
      expectedPotential W (encode U.toList v) := by
  simp only [expectedPotential, encode_map]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← Finset.mul_sum, sectorDecomposition]


/-- The potential for the scaled tests uses the unnormalized matrix βF. -/
def scaledTests (β : ℝ) (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ) :=
  fun D x y => β • F D x y

/-- A physical query charges the revealed second moment times its mass
on hidden addresses, with all oracle weights retained. -/
theorem sharpPhysicalDrift (O : Query X Y Q) (U : Finset X)
    (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ D x, x ∈ U → ∀ a, F (update D x a) = F D)
    (h₀ : ∀ D x y, 0 ≤ F D x y) (h₁ : ∀ D x y, F D x y ≤ 1)
    {β : ℝ} (hb : 0 < β)
    (ε : Database X Y → ℝ) (he : ∀ D, 0 ≤ ε D)
    (hε : ∀ D j, j ∈ U → ∀ a, ε (update D j a) = ε D)
    (avg : ∀ D x, TestMoment (F D x) (ε D))
    (v : (X → Y) → Wave Q) :
    let W := fun D => weight U (scaledTests β F D) D
    expectedPotential W (encode U.toList (fun H => permute (O.perm H) (v H))) ≤
      expectedPotential W (encode U.toList v) + 2 * (Real.exp β - 1) *
        ∑ x ∈ U, ∑ H, ε (labelEmbedding X Y H) * ‖addressSector O (some x) (v H)‖ ^ 2 := by
  intro W
  let c := 2 * (Real.exp β - 1)
  let J := fun x : X => fun H => addressSector O (some x) (v H)
  have hw D : 0 ≤ W D :=
    weight_nonneg U _ (fun x y => smul_nonneg hb.le (h₀ D x y)) D
  have one (x : X) : expectedPotential W
      (encode U.toList (fun H => addressSector O (some x) (permute (O.perm H) (v H)))) ≤
      expectedPotential W (encode U.toList (J x)) +
        (if x ∈ U then c * ∑ H, ε (labelEmbedding X Y H) * ‖J x H‖ ^ 2 else 0) := by
    rw [encoded_query]
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, ite_eq_left hx]
      let Fx := fun (R : Outside X Y x) => F (put x R none) x
      have hadd (R : Outside X Y x) (y : Y) :
          W (put x R (some y)) = W (put x R none) + β • Fx R y := by
        have hi := locality (put x R none) x hx (some y)
        rw [update_put] at hi
        unfold W scaledTests
        rw [hi, weight_put _ hx]
      exact sharpDatabaseDrift x U hx W Fx hw hb hadd (fun R => h₀ _ x) (fun R => h₁ _ x)
        ε he hε (fun R => avg _ x) (fun a => shiftLabel O a) (fun a w => norm_permute _ w) (J x)
    · rw [ite_eq_right hx, ite_eq_right hx, add_zero]
      apply le_of_eq
      unfold expectedPotential
      apply sum_congr rfl
      intro D _
      change matrixPotential (W D) * ‖permute _ _‖ ^ 2 = _
      rw [norm_permute]
  rw [← sharpDecompose O U W, ← sharpDecompose O U W v, Fintype.sum_option,
    Fintype.sum_option, add_assoc]
  simp only [sharpSkip]
  have h := sum_le_sum (s := univ) (fun x _ => one x)
  simpa only [sum_add_distrib, sum_ite_mem, univ_inter, ← Finset.mul_sum, add_assoc] using
    add_le_add_right h (expectedPotential W (encode U.toList (fun H => addressSector O none (v H))))

private def sharpKraus (K : Instrument Q Q B) (b : B) : Wave Q →ₗ[ℝ] Wave Q :=
  ((WithLp.linearEquiv 2 ℝ (Q → ℂ)).symm.toLinearMap.comp ((K.map b).restrictScalars ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (Q → ℂ)).toLinearMap

omit [Nonempty Y] in
private theorem sharpInstrument (K : Instrument Q Q B) (U : Finset X)
    (W : Database X Y → Matrix (Fin d) (Fin d) ℂ) (hw : ∀ D, 0 ≤ W D)
    (v : (X → Y) → Wave Q) :
    (∑ b, expectedPotential W (encode U.toList (fun H => sharpKraus K b (v H)))) ≤
      expectedPotential W (encode U.toList v) := by
  unfold expectedPotential
  simp only [encode_map]
  rw [sum_comm]
  apply sum_le_sum
  intro D _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (matrixPotential_nonneg _ (hw D))
  simp only [PiLp.norm_sq_eq_of_L2]
  exact K.trace_le _

theorem sharpPrefixStart (init : B → Q → ℂ) (U : Finset X)
    (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ) :
    prefixPotential (.start : Circuit X Y Q B 0) init U F = 0 := by
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro D _
  by_cases h : ∀ x ∈ U, D x = none
  · have hz : weight U (F D) D = 0 := sum_eq_zero fun x hx => by rw [h x hx]; rfl
    change matrixPotential (weight U (F D) D) * _ = _
    rw [hz, matrixPotential_zero, zero_mul]
  · push Not at h
    obtain ⟨x,hx,hn⟩ := h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hn
    have he := constant_recorded_zero U.toList U.nodup_toList x (by simpa using hx)
      (WithLp.toLp 2 (init b) : Wave Q) D y hy
    change matrixPotential _ * ‖onCells U.toList (ordinary (fun _ => WithLp.toLp 2 (init b))) D‖ ^ 2 = _
    rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]


/-- Query probability in a hidden address sector on a fixed ordinary oracle. -/
def hiddenQueryMass {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (init : B → Q → ℂ)
    (U : Finset X) (H : X → Y) : ℝ :=
  ∑ h, ∑ x ∈ U, ‖addressSector O (some x) (state P init h H)‖ ^ 2

/-- One prefix step, including all Kraus branches. -/
theorem sharpPrefixStep {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (K : Instrument Q Q B)
    (init : B → Q → ℂ) (U : Finset X) (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ D x, x ∈ U → ∀ a, F (update D x a) = F D)
    (h₀ : ∀ D x y, 0 ≤ F D x y) (h₁ : ∀ D x y, F D x y ≤ 1)
    {β : ℝ} (hb : 0 < β) (ε : Database X Y → ℝ) (he : ∀ D, 0 ≤ ε D)
    (hε : ∀ D j, j ∈ U → ∀ a, ε (update D j a) = ε D)
    (avg : ∀ D x, TestMoment (F D x) (ε D)) :
    prefixPotential (P.step O K) init U (scaledTests β F) ≤
      prefixPotential P init U (scaledTests β F) + 2 * (Real.exp β - 1) *
      ∑ H, hiddenQueryMass P O init U H * ε (labelEmbedding X Y H) := by
  let W := fun D => weight U (scaledTests β F D) D
  let c := 2 * (Real.exp β - 1)
  have step (h : History B t) :
      ∑ b, expectedPotential W (encode U.toList (state (P.step O K) init (h,b))) ≤
      expectedPotential W (encode U.toList (state P init h)) + c *
        ∑ x ∈ U, ∑ H, ε (labelEmbedding X Y H) * ‖addressSector O (some x) (state P init h H)‖ ^ 2 :=
    (sharpInstrument K U W (fun D => weight_nonneg U _
      (fun x y => smul_nonneg hb.le (h₀ D x y)) D)
      (fun H => permute (O.perm H) (state P init h H))).trans
      (sharpPhysicalDrift O U F locality h₀ h₁ hb ε he hε avg (state P init h))
  change (∑ p : History B t × B, expectedPotential W (encode U.toList (state (P.step O K) init p))) ≤ _
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun h _ => step h).trans_eq
  simp only [sum_add_distrib, ← Finset.mul_sum, prefixPotential, hiddenQueryMass, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := (univ : Finset (X → Y))) (t := (univ : Finset (History B t)))]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm]

end
end Collision.HiddenDatabase
