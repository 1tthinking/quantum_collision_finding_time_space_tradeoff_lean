module

public import Collision.Moment
public import Collision.Query

/-! The progress norm at an actual circuit cut. A final oracle-independent
instrument contracts the moment, including when it discards part of the workspace. -/

@[expose] public section

namespace Collision

open scoped BigOperators
open Finset Function

noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] 

/-- Write the pair moment with the norm over all amplitudes innermost. -/
theorem pairMoment_eq {R : Type} [Fintype R] (ψ : (X → Y) → R → ℂ) :
    pairMoment ψ = ∑ q : AddressPair X, 𝔼 H, 𝔼 z, ∑ r, ‖mixedDiff (fun G => ψ G r) q H z‖ ^ 2 := by
  unfold pairMoment
  rw [sum_comm]
  simp_rw [expect_sum_comm]

/-- Postprocessing on the accessible register is contractive for the mixed-difference
moment, even in the presence of an inaccessible reference `I`. -/
theorem pairMoment_instrument {Q R B I : Type} [Fintype Q] [Fintype R] [Fintype B] [Fintype I]
    (K : Instrument Q R B) (ψ : (X → Y) → I → Q → ℂ) :
    pairMoment (fun H (p : R × (I × B)) => K.map p.2.2 (ψ H p.2.1) p.1) ≤
    pairMoment (fun H (p : I × Q) => ψ H p.1 p.2) := by
  rw [pairMoment_eq, pairMoment_eq]
  refine sum_le_sum fun q _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
  let v (i : I) := mixedDiff (fun G => ψ G i) q H z
  have h (r : R) (i : I) (b : B) : mixedDiff (fun G => K.map b (ψ G i) r) q H z = K.map b (v i) r := by
    simp [v, mixedDiff]
  simp only [Fintype.sum_prod_type, h]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact K.trace_le (v i)

variable {Q B : Type} [Fintype Q] [Fintype B]

/-- The moment of the amplitudes immediately after a given sequence of query slots. -/
def Circuit.moment {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) : ℝ :=
  pairMoment (fun H (p : History B t × Q) => P.run init H p.1 p.2)

/-- Progress after `j` slots of a circuit. At and beyond its last cut use the final moment. -/
def Circuit.progress (init : B → Q → ℂ) : {t : ℕ} → Circuit X Y Q B t → ℕ → ℝ
  | 0, .start, _ => 0
  | t+1, P@(.step prev _ _), j => if j ≤ t then prev.progress init j else √(P.moment init)

theorem Circuit.progress_zero {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.progress init 0 = 0 := by induction P <;> simp [Circuit.progress, *]

private theorem pairMoment_nonneg {R : Type} [Fintype R] (ψ : (X → Y) → R → ℂ) :
    0 ≤ pairMoment ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem Circuit.progress_last {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.progress init t = √(P.moment init) := by
  cases P with
  | start => simp [progress, moment, pairMoment, mixedDiff, Circuit.run]
  | step => simp [progress]

theorem Circuit.moment_nonneg {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    0 ≤ P.moment init := pairMoment_nonneg _

variable [DecidableEq Y] [Nonempty Y]

omit [DecidableEq Y] in
/-- After arbitrarily many queries, at most `N²` ordered pairs contribute, each
with at most sixteen units of squared difference for a subnormalized state. -/
theorem Circuit.moment_domainCap {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) : P.moment init ≤ 16 * (Fintype.card X : ℝ) ^ 2 := by
  let ψ (H : X → Y) (p : History B t × Q) := P.run init H p.1 p.2
  have hm (H : X → Y) : ∑ p, ‖ψ H p‖ ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]; exact (P.run_mass_le init H).trans hinit
  have hpair (q : AddressPair X) (H : X → Y) (z : Y) :
      (∑ p, ‖mixedDiff (fun G => ψ G p) q H z‖ ^ 2) ≤ 16 := by
    apply (sum_le_sum (s := univ) (fun p _ => mixedDiff_sq_le (fun G => ψ G p) q H z)).trans
    rw [← mul_sum]; simp only [sum_add_distrib]
    linarith [hm (update (update H q.left z) q.right z), hm (update H q.left z), hm (update H q.right z), hm H]
  have hcard : Fintype.card (AddressPair X) ≤ Fintype.card (X × X) :=
    Fintype.card_le_of_injective (fun q => (q.left, q.right)) fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by simpa using h
  change pairMoment ψ ≤ _
  rw [pairMoment_eq]
  calc
    _ ≤ ∑ _ : AddressPair X, (16 : ℝ) := sum_le_sum fun q _ => expect_le univ_nonempty
        (fun H _ => expect_le univ_nonempty (fun z _ => hpair q H z))
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.card_prod, ← sq] at hcard
      linarith only [(by exact_mod_cast hcard : (Fintype.card (AddressPair X) : ℝ) ≤ (Fintype.card X : ℝ)^2)]

variable {R : Type} [Fintype R] {T S : ℕ}

/-- The link from the algorithm's actual success probability to its pre-readout progress. -/
theorem Algorithm.extract (A : Algorithm X Y R T S) (pair : R → AddressPair X) :
    (Fintype.card Y : ℝ) * success pair A.reportProb ≤ 4 * ((A.circuit.progress A.init T) ^ 2 + 3) := by
  let ψ (H : X → Y) (p : R × A.Env) := A.amp H p.1 p.2
  have hs : success pair A.reportProb = success (fun p : R × A.Env => pair p.1)
      (fun H p => ‖ψ H p‖ ^ 2) := by
    unfold success
    apply expect_congr rfl
    intro H _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    by_cases h : H (pair r).left = H (pair r).right <;> simp [h, Algorithm.reportProb, ψ]
  have hn (H : X → Y) : ∑ p, ‖ψ H p‖ ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]; exact A.sum_reportProb_le_one H
  rw [hs, Circuit.progress_last, Real.sq_sqrt (A.circuit.moment_nonneg A.init)]
  exact (success_le_pairMoment _ ψ hn).trans (by
    have h := pairMoment_instrument A.readout (fun H => A.circuit.run A.init H)
    change pairMoment ψ ≤ A.circuit.moment A.init at h
    linarith)

end
end Collision
