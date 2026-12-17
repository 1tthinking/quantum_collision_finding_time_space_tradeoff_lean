module

public import Collision.HiddenCircuit

/-! Lemma 5.5 for one-address tests on a quantum circuit prefix. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Matrix Finset PartialCompression QueryBound
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Classical
noncomputable section

variable {X Y Q B Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [Fintype Ω] {d : ℕ} [Nonempty (Fin d)]

/-- A prefix state on the accessible register with its inaccessible branch fixed. -/
def state {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (h : History B t) (H : X → Y) : Wave Q :=
  WithLp.toLp 2 (P.run init H h)

private def kraus (K : Instrument Q Q B) (b : B) : Wave Q →ₗ[ℝ] Wave Q :=
  ((WithLp.linearEquiv 2 ℝ (Q → ℂ)).symm.toLinearMap.comp ((K.map b).restrictScalars ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (Q → ℂ)).toLinearMap

omit [Nonempty Y] in
private theorem instrument_drift (K : Instrument Q Q B) (U : Finset X)
    (W : Database X Y → Matrix (Fin d) (Fin d) ℂ) (hw : ∀ D, 0 ≤ W D)
    (v : (X → Y) → Wave Q) :
    (∑ b, expectedPotential W (encode U.toList (fun H => kraus K b (v H)))) ≤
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

/-- Unnormalized expectation over all truth tables; normalization is by their
cardinality. The Kraus indices and inaccessible initial indices are summed out. -/
def prefixPotential {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (U : Finset X) (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ h, expectedPotential (fun D => weight U (F D) D) (encode U.toList (state P init h))

private theorem prefix_start (init : B → Q → ℂ) (U : Finset X)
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

/-- The total ordinary query mass on a given address before a slot. -/
private def queryMass {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (init : B → Q → ℂ) (x : X) : ℝ :=
  ∑ h, ∑ H, ‖addressSector O (some x) (state P init h H)‖ ^ 2

private theorem prefix_step {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (K : Instrument Q Q B)
    (init : B → Q → ℂ) (U : Finset X) (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ D x, x ∈ U → ∀ a, F (Function.update D x a) = F D)
    (h₀ : ∀ D x y, 0 ≤ F D x y) (h₁ : ∀ D x y, F D x y ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (avg : ∀ D x, ∑ y, F D x y ≤ (Fintype.card Y * u : ℝ) • 1) :
    prefixPotential (P.step O K) init U F ≤ prefixPotential P init U F +
      16 * Real.sqrt ((Real.exp 1 - 1)*u) * ∑ x ∈ U, queryMass P O init x := by
  let W := fun D => weight U (F D) D
  let c := 16 * Real.sqrt ((Real.exp 1 - 1)*u)
  have step (h : History B t) :
      ∑ b, expectedPotential W (encode U.toList (state (P.step O K) init (h,b))) ≤
      expectedPotential W (encode U.toList (state P init h)) + c *
        ∑ x ∈ U, ∑ H, ‖addressSector O (some x) (state P init h H)‖ ^ 2 :=
    (instrument_drift K U W (fun D => weight_nonneg U _ (h₀ D) D)
      (fun H => permute (O.perm H) (state P init h H))).trans
      (physicalQueryDrift O U F locality h₀ h₁ u hu avg (state P init h))
  change (∑ p : History B t × B, expectedPotential W (encode U.toList (state (P.step O K) init p))) ≤ _
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun h _ => step h).trans_eq
  simp only [sum_add_distrib, ← Finset.mul_sum, prefixPotential, queryMass]
  rw [Finset.sum_comm (s := (univ : Finset (History B t))) (t := U)]

omit [Nonempty Y] in
private theorem queryMass_le {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (init : B → Q → ℂ) :
    (∑ x, queryMass P O init x) ≤ (Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b) := by
  have ae (H : X → Y) (h : History B t) :
      ∑ x, ‖addressSector O (some x) (state P init h H)‖ ^ 2 ≤ mass (P.run init H h) := by
    have he := sectorDecomposition O (state P init h H)
    rw [Fintype.sum_option] at he
    have hn := sq_nonneg ‖addressSector O none (state P init h H)‖
    change _ ≤ ∑ q, ‖state P init h H q‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2]
    linarith
  have h (H : X → Y) := (sum_le_sum (fun e _ => ae H e)).trans (P.run_mass_le init H)
  calc (∑ x, queryMass P O init x) = ∑ H, ∑ e, ∑ x, ‖addressSector O (some x) (state P init e H)‖ ^ 2 := by
         unfold queryMass
         rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset (X → Y)))]; rw [sum_comm]
       _ ≤ ∑ _ : X → Y, ∑ b, mass (init b) := sum_le_sum (fun H _ => h H)
       _ = _ := by simp

/-- The expected log-trace potential accumulated by an actual `t`-query circuit.
The queried-address marginal is independent of the independently sampled mask. -/
theorem hiddenPrefixPotential {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then p ω else 0) = δ)
    (F : Ω → Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, F ω (Function.update D x a) = F ω D)
    (h₀ : ∀ ω D x y, 0 ≤ F ω D x y) (h₁ : ∀ ω D x y, F ω D x y ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (avg : ∀ ω D x, ∑ y, F ω D x y ≤ (Fintype.card Y * u : ℝ) • 1) :
    (∑ ω, p ω * prefixPotential P init (U ω) (F ω)) ≤
      (t : ℝ) * (16 * Real.sqrt ((Real.exp 1-1)*u) * δ) *
        ((Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b)) := by
  let c := 16 * Real.sqrt ((Real.exp 1-1)*u)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  induction P with
  | start => simp [prefix_start]
  | @step t P O K ih =>
    have h := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left
      (prefix_step P O K init (U ω) (F ω) (locality ω) (h₀ ω) (h₁ ω) u hu (avg ω)) (hp ω))
    apply h.trans
    simp only [mul_add, sum_add_distrib]
    have hs : (∑ ω, p ω * (c * ∑ x ∈ U ω, queryMass P O init x)) = c * δ * ∑ x, queryMass P O init x := by
      calc _ = c * ∑ ω, p ω * ∑ x, if x ∈ U ω then queryMass P O init x else 0 := by
             simp only [sum_ite_mem, univ_inter, Finset.mul_sum]
             exact sum_congr rfl fun ω _ => sum_congr rfl fun x _ => by ring
           _ = _ := by
             have hm := maskedMass p (fun ω x => decide (x ∈ U ω)) δ (by simpa using marginal) (queryMass P O init)
             have hh : (∑ ω, p ω * ∑ x, if x ∈ U ω then queryMass P O init x else 0) = δ * ∑ x, queryMass P O init x := by simpa using hm
             rw [hh]; ring
    change (∑ ω, p ω * prefixPotential P init (U ω) (F ω)) +
      (∑ ω, p ω * (c * ∑ x ∈ U ω, queryMass P O init x)) ≤ _
    rw [hs]
    have htot := mul_le_mul_of_nonneg_left (queryMass_le P O init) (mul_nonneg hc hδ)
    push_cast
    dsimp [c] at *
    linarith

private theorem encoded_mass_le {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (U : Finset X) :
    (∑ h, ∑ D, ‖encode U.toList (state P init h) D‖ ^ 2) ≤
      (Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b) := by
  simp only [encode, oracle_marginal]
  rw [sum_comm]
  calc _ ≤ ∑ _ : X → Y, ∑ b, mass (init b) := by
         exact sum_le_sum fun H _ => by
           simpa only [state, PiLp.norm_sq_eq_of_L2, mass, WithLp.ofLp_toLp] using P.run_mass_le init H
       _ = _ := by simp

/-- The spectral-norm form of the one-address hidden-database bound (Lemma 5.5).
All database amplitudes come from the concrete prefix, including its private Kraus
history. The oracle sum is unnormalized. -/
theorem hiddenPrefixBound {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then p ω else 0) = δ)
    (F : Ω → Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, F ω (Function.update D x a) = F ω D)
    (h₀ : ∀ ω D x y, 0 ≤ F ω D x y) (h₁ : ∀ ω D x y, F ω D x y ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (avg : ∀ ω D x, ∑ y, F ω D x y ≤ (Fintype.card Y * u : ℝ) • 1) :
    (∑ ω, p ω * ∑ h, ∑ D, ‖weight (U ω) (F ω D) D‖ * ‖encode (U ω).toList (state P init h) D‖ ^ 2) ≤
      ((Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b)) *
        (Real.log d + (t : ℝ) * (16 * Real.sqrt ((Real.exp 1-1)*u) * δ)) := by
  let m := (Fintype.card (X → Y) : ℝ) * ∑ b, mass (init b)
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by
    have hd : 0 < d := by simpa using Fintype.card_pos (α := Fin d)
    exact_mod_cast Nat.succ_le_of_lt hd)
  have bound (ω : Ω) :
      (∑ h, ∑ D, ‖weight (U ω) (F ω D) D‖ * ‖encode (U ω).toList (state P init h) D‖ ^ 2) ≤
      Real.log d * m + prefixPotential P init (U ω) (F ω) := by
    have q (D : Database X Y) : ‖weight (U ω) (F ω D) D‖ ≤ Real.log d + matrixPotential (weight (U ω) (F ω D) D) := by
      simpa using norm_le_log_card_add_potential _ (weight_nonneg (U ω) _ (h₀ ω D) D)
    calc _ ≤ ∑ h, ∑ D, (Real.log d + matrixPotential (weight (U ω) (F ω D) D)) *
             ‖encode (U ω).toList (state P init h) D‖ ^ 2 :=
               sum_le_sum fun h _ => sum_le_sum fun D _ => mul_le_mul_of_nonneg_right (q D) (sq_nonneg _)
         _ = Real.log d * (∑ h, ∑ D, ‖encode (U ω).toList (state P init h) D‖ ^ 2) +
             prefixPotential P init (U ω) (F ω) := by
               simp only [prefixPotential, expectedPotential, add_mul, sum_add_distrib, Finset.mul_sum]
         _ ≤ _ := by gcongr; exact encoded_mass_le P init (U ω)
  have h := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (bound ω) (hp ω))
  apply h.trans
  rw [show (∑ i, p i * (Real.log d * m + prefixPotential P init (U i) (F i))) =
      Real.log d * m + ∑ i, p i * prefixPotential P init (U i) (F i) by
    simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]]
  have he := hiddenPrefixPotential P init p hp U δ hδ marginal F locality h₀ h₁ u hu avg
  dsimp [m]
  linarith

end
end Collision.HiddenDatabase
