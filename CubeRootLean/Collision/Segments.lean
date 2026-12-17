module

public import Collision.Blocks
public import Collision.BlockOperator

/-! # Factoring a block at a circuit cut

The prefix history stays inaccessible to the suffix. Splitting and reordering the
history indices makes this tensor identity explicit without charging the history to
the operator on the accessible register. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [Fintype Q] [Fintype B]

/-- Kraus outcomes for a segment, excluding any initial purification. -/
def Outcomes (B : Type) : ℕ → Type
  | 0 => PUnit
  | n+1 => Outcomes B n × B

instance (B : Type) [Fintype B] (n : ℕ) : Fintype (Outcomes B n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Outcomes B n × B))

def append {t : ℕ} (L : Circuit X Y Q B t) : {b : ℕ} → Circuit X Y Q B b → Circuit X Y Q B (t+b)
  | _, .start => L
  | _, .step D O K => (L.append D).step O K

/-- Complete histories split into prefix histories and new outcomes. -/
def splitHistory (B : Type) (t : ℕ) : (b : ℕ) → History B (t+b) ≃ History B t × Outcomes B b
  | 0 => (Equiv.prodPUnit (History B t)).symm
  | b+1 => ((splitHistory B t b).prodCongr (Equiv.refl B)).trans (Equiv.prodAssoc _ _ _)

/-- Evolve one vector already present at the cut. -/
def runSegment (v : Q → ℂ) (H : X → Y) : {b : ℕ} → Circuit X Y Q B b → Outcomes B b → Q → ℂ
  | _, .start, _ => v
  | _, .step D O K, (h,k) => K.map k (fun q => D.runSegment v H h ((O.perm H).symm q))

private theorem before_cut {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (G H : X → Y) :
    P.twoOracle init n G H = P.run init G := by
  exact twoOracle_before P init n le_rfl G H

/-- A prefix run with `G` supplies one branch vector to a suffix run with `H`. -/
theorem append_twoOracle {t b : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (G H : X → Y) (e : History B (t+b)) :
    (L.append D).twoOracle init t G H e =
    D.runSegment (L.run init G (splitHistory B t b e).1) H (splitHistory B t b e).2 := by
  induction D with
  | start => exact congrFun (before_cut L init G H) e
  | @step b D O K ih =>
    rcases e with ⟨e,k⟩
    funext q
    change K.map k (fun j => (L.append D).twoOracle init t G H e ((O.perm (if t+b < t then G else H)).symm j)) q = _
    rw [ite_eq_right (by omega), ih]
    rfl

def splitInitial (B : Type) : (b : ℕ) → History B b ≃ B × Outcomes B b
  | 0 => (Equiv.prodPUnit B).symm
  | b+1 => ((splitInitial B b).prodCongr (Equiv.refl B)).trans (Equiv.prodAssoc _ _ _)

/-- The initial branch of a standalone block simply selects its input. -/
theorem run_is_segment {b : ℕ} (D : Circuit X Y Q B b) (init : B → Q → ℂ) (H : X → Y)
    (e : History B b) : D.run init H e =
    D.runSegment (init (splitInitial B b e).1) H
      (splitInitial B b e).2 := by
  induction D with
  | start => rfl
  | step D O K ih =>
    rcases e with ⟨e,k⟩
    simp only [run, ih e]
    rfl

/-- There is a chronological prefix/suffix factorization at every valid cut. -/
theorem split_exists {n : ℕ} (P : Circuit X Y Q B n) (t : ℕ) (ht : t ≤ n) :
    ∃ (b : ℕ) (L : Circuit X Y Q B t) (D : Circuit X Y Q B b),
      (⟨n, P⟩ : (m : ℕ) × Circuit X Y Q B m) = ⟨t+b, L.append D⟩ := by
  induction P with
  | start => have := Nat.eq_zero_of_le_zero ht; subst t; exact ⟨0, .start, .start, rfl⟩
  | @step n P O K ih =>
    by_cases h : t = n+1
    · subst t; exact ⟨0, P.step O K, .start, rfl⟩
    · obtain ⟨b,L,D,heq⟩ := ih (by omega)
      exact ⟨b+1,L,D.step O K,congrArg (fun s : (m : ℕ) × Circuit X Y Q B m =>
        (⟨s.1+1,s.2.step O K⟩ : (m : ℕ) × Circuit X Y Q B m)) heq⟩

/-- Number of slots actually executed in a capped prefix. -/
theorem atCut_length {T : ℕ} (P : Circuit X Y Q B T) (j : ℕ) : (P.atCut j).1 = min j T := by
  induction P with
  | start => simp [atCut]
  | @step n P O K ih =>
    by_cases h : j ≤ n
    · rw [atCut, ite_eq_left h, ih]; omega
    · rw [atCut, ite_eq_right h]; simp; omega

@[simp] theorem runSegment_zero {b : ℕ} (D : Circuit X Y Q B b) (H : X → Y) (e : Outcomes B b) :
    D.runSegment 0 H e = 0 := by
  induction D with
  | start => rfl
  | step D O K ih =>
    rcases e with ⟨o,k⟩
    change K.map k (fun q => D.runSegment 0 H o _) = 0
    simp only [ih, Pi.zero_apply]
    exact map_zero _

private theorem segment_mass {b : ℕ} (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    ∑ e, mass (D.runSegment v H e) ≤ mass v := by
  induction D with
  | start => change ∑ _e : PUnit, mass v ≤ _; simp
  | @step b D O K ih =>
    change ∑ e : Outcomes B b × B, mass (K.map e.2 (fun q => D.runSegment v H e.1 ((O.perm H).symm q))) ≤ _
    rw [Fintype.sum_prod_type]
    apply (sum_le_sum fun e _ => K.trace_le (fun q => D.runSegment v H e ((O.perm H).symm q))).trans
    exact (sum_congr rfl (fun e _ => (O.perm H).symm.sum_comp
      (fun q => ‖D.runSegment v H e q‖^2))).le.trans ih

variable [Fintype X] [DecidableEq X] [Fintype Y]

/-- The pointwise quadratic cost of the multi-change term on one incoming vector. -/
def localValue {b : ℕ} (D : Circuit X Y Q B b) (H : X → Y) (v : Q → ℂ) : ℝ :=
  𝔼 z, ∑ p, ∑ e, mass (mixedDiff (fun G => D.runSegment v G e) p H z)

omit [Fintype X] [Fintype Y] in
private theorem pair_seed [DecidableEq B] {b : ℕ} (D : Circuit X Y Q B b) (κ : B)
    (H : X → Y) (p : AddressPair X) (z : Y) (v : Register Q) :
    D.atPair (seed κ v) H z p = ∑ e, mass (mixedDiff (fun G => D.runSegment v.ofLp G e) p H z) := by
  let F (e : B × Outcomes B b) := mass (mixedDiff (fun G => D.runSegment ((seed κ v) e.1) G e.2) p H z)
  have he : D.atPair (seed κ v) H z p = ∑ e, F (splitInitial B b e) := by
    unfold atPair F
    simp only [run_is_segment]
  rw [he, Equiv.sum_comp, Fintype.sum_prod_type]
  rw [sum_eq_single κ]
  · simp [F, seed]
  · intro j _ hj
    simp [F, seed, Pi.single_eq_of_ne hj, mixedDiff, mass]
  · simp

theorem localValue_eq {b : ℕ} [DecidableEq B] [Nonempty Y] (D : Circuit X Y Q B b) (κ : B)
    (H : X → Y) (v : Register Q) : D.localValue H v.ofLp = ‖D.testMap κ H v‖^2 := by
  rw [norm_testMap]
  simp only [localValue, pair_seed]

/-- Factor the cost across the cut as a sum of quadratic costs on incoming histories. -/
theorem local_append {t b : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) :
    termNorm ((L.append D).localTerm init t)^2 = 𝔼 H, ∑ h, D.localValue H (L.run init H h) := by
  have hp (p : AddressPair X) (H : X → Y) (z : Y) :
      (∑ e, ‖(L.append D).localTerm init t p H z e‖^2) =
      ∑ h, ∑ e, mass (mixedDiff (fun G => D.runSegment (L.run init H h) G e) p H z) := by
    let F (he : History B t × Outcomes B b) := mass (mixedDiff
      (fun G => D.runSegment (L.run init H he.1) G he.2) p H z)
    rw [Fintype.sum_prod_type]
    change (∑ e : History B (t+b), _) = _
    calc _ = ∑ e, F (splitHistory B t b e) := by
                  simp only [F, localTerm, kernel, mixedDiff, mass, append_twoOracle, Pi.sub_apply, Pi.add_apply]
         _ = _ := ((splitHistory B t b).sum_comp F).trans (Fintype.sum_prod_type F)
  rw [termNorm, Real.sq_sqrt (by positivity)]
  simp only [hp, localValue, expect_sum_comm]
  rw [sum_comm]

private theorem four_sq (a c d f : ℂ) :
    ‖a - c - d + f‖^2 ≤ 4*(‖a‖^2 + ‖c‖^2 + ‖d‖^2 + ‖f‖^2) := by
  have h : ‖a - c - d + f‖ ≤ ‖a‖ + ‖c‖ + ‖d‖ + ‖f‖ := by
    linarith only [norm_add_le (a-c-d) f, norm_sub_le (a-c) d, norm_sub_le a c]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖a‖-‖c‖),
    sq_nonneg (‖a‖-‖d‖), sq_nonneg (‖a‖-‖f‖), sq_nonneg (‖c‖-‖d‖),
    sq_nonneg (‖c‖-‖f‖), sq_nonneg (‖d‖-‖f‖)]

/-- Worst-case estimate used on the exceptional trace-moment event. -/
theorem localValue_crude [Nonempty Y] {b : ℕ} (D : Circuit X Y Q B b) (H : X → Y) (v : Q → ℂ) :
    D.localValue H v ≤ 16*(Fintype.card X : ℝ)^2*mass v := by
  have hv : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
  have hc (p : AddressPair X) (z : Y) :
      ∑ e, mass (mixedDiff (fun G => D.runSegment v G e) p H z) ≤ 16*mass v := by
    let G := update (update H p.left z) p.right z
    let L := update H p.left z
    let R := update H p.right z
    have h := sum_le_sum (s := univ) fun e _ => sum_le_sum (s := univ) fun k _ =>
      four_sq (D.runSegment v G e k) (D.runSegment v L e k) (D.runSegment v R e k) (D.runSegment v H e k)
    simp only [← mul_sum, sum_add_distrib] at h
    change (∑ e, mass (mixedDiff (fun G => D.runSegment v G e) p H z)) ≤
      4*((∑ e, mass (D.runSegment v G e)) + (∑ e, mass (D.runSegment v L e)) +
        (∑ e, mass (D.runSegment v R e)) + ∑ e, mass (D.runSegment v H e)) at h
    linarith only [h, segment_mass D v G, segment_mass D v L, segment_mass D v R, segment_mass D v H]
  unfold localValue
  apply expect_le univ_nonempty
  intro z _
  apply (sum_le_sum (fun p _ => hc p z)).trans
  have h := Query.sum_pairs_le (X := X) (fun _ _ => 16*mass v) (fun _ _ => by positivity)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h ⊢
  linarith

theorem localValue_opNorm [DecidableEq B] [Nonempty Y] {b : ℕ} (D : Circuit X Y Q B b)
    (κ : B) (H : X → Y) (v : Q → ℂ) : D.localValue H v ≤ ‖D.testEffect κ H‖ * mass v := by
  let u : Register Q := WithLp.toLp 2 v
  have hkey : D.localValue H v = (inner ℂ (D.testEffect κ H u) u).re := by
    rw [testEffect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    change _ = ((‖D.testMap κ H u‖ : ℂ)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact D.localValue_eq κ H u
  rw [hkey]
  have hm : mass v = ‖u‖^2 := (PiLp.norm_sq_eq_of_L2 _ u).symm
  calc _ ≤ ‖inner ℂ (D.testEffect κ H u) u‖ := Complex.re_le_norm _
       _ ≤ ‖D.testEffect κ H u‖ * ‖u‖ := norm_inner_le_norm _ _
       _ ≤ _ := by rw [hm, sq, ← mul_assoc]; gcongr; exact (D.testEffect κ H).le_opNorm u

end
end Collision.Circuit
