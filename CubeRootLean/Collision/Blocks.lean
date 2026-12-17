module

public import Collision.Progress
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Two-cell product rule across a query block

A cut exposes two independent arguments of the same circuit: the truth table used by
the prefix and the truth table used by the continuation. Formula (4.1) is a finite
difference identity on those arguments. A common continuation contracts the incoming
moment even when the continuation has inaccessible Kraus outcomes.
-/

@[expose] public section
namespace Collision
open Function Finset
open scoped BigOperators
noncomputable section

namespace Circuit
variable {X Y Q B : Type} [Fintype Q] [Fintype B]

/-- Execute the same coherent query circuit with two truth tables at a specified cut. -/
def twoOracle (init : B → Q → ℂ) (cut : ℕ) (G H : X → Y) :
    {n : ℕ} → Circuit X Y Q B n → History B n → Q → ℂ
  | _, .start, h => init h
  | _, .step (t := n) P O K, (h,b) =>
      K.map b (fun k => P.twoOracle init cut G H h ((O.perm (if n < cut then G else H)).symm k))

@[simp] theorem twoOracle_same {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ)
    (cut : ℕ) (H : X → Y) : P.twoOracle init cut H H = P.run init H := by
  induction P with
  | start => rfl
  | step P O K ih => funext ⟨h,b⟩ k; simp [twoOracle, run, ih]

theorem twoOracle_before {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ)
    (cut : ℕ) (hc : n ≤ cut) (G H : X → Y) : P.twoOracle init cut G H = P.run init G := by
  induction P with
  | start => rfl
  | @step n P O K ih =>
    funext ⟨h,b⟩ k
    simp [twoOracle, run, show n < cut by omega, ih (by omega)]

/-- The prefix ending at the given slot, capped at the end of the circuit. -/
def atCut (j : ℕ) : {n : ℕ} → Circuit X Y Q B n → (m : ℕ) × Circuit X Y Q B m
  | _, .start => ⟨0, .start⟩
  | _, .step (t := n) prev O K => if j ≤ n then prev.atCut j else ⟨n+1, .step prev O K⟩

private theorem cut_step_le {n j : ℕ} (P : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) (h : j ≤ n) : (P.step O K).atCut j = P.atCut j := by
  rw [atCut, ite_eq_left h]

private theorem cut_step_gt {n j : ℕ} (P : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) (h : ¬j ≤ n) : (P.step O K).atCut j = ⟨n+1, P.step O K⟩ := by
  rw [atCut, ite_eq_right h]

private theorem nested_cut {n : ℕ} (P : Circuit X Y Q B n) {i j : ℕ} (hij : i ≤ j) :
    (P.atCut j).2.atCut i = P.atCut i := by
  induction P with
  | start => rfl
  | @step n P O K ih =>
    by_cases hj : j ≤ n
    · rw [cut_step_le _ _ _ hj, cut_step_le _ _ _ (hij.trans hj)]; exact ih
    · rw [cut_step_gt _ _ _ hj]

variable [Fintype X] [DecidableEq X] [Fintype Y]

private theorem progress_cut {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (j : ℕ) :
    P.progress init j = √((P.atCut j).2.moment init) := by
  induction P with
  | start => simp [progress, atCut, moment, pairMoment, mixedDiff, run]
  | @step n P O K ih =>
    by_cases hj : j ≤ n
    · rw [cut_step_le _ _ _ hj, progress, ite_eq_left hj]; exact ih
    · rw [cut_step_gt _ _ _ hj, progress, ite_eq_right hj]

/-- A term of the block product rule at one pair, one truth table and one proposal.
The final index carries the whole output basis (workspace and inaccessible history). -/
abbrev Term (X Y I : Type) := AddressPair X → (X → Y) → Y → I → ℂ

/-- The uniform weighted direct-sum norm in (4.2), after imposing equal proposals. -/
def termNorm {I : Type} [Fintype I] (u : Term X Y I) : ℝ :=
  √(∑ p, 𝔼 H, 𝔼 z, ∑ e, ‖u p H z e‖ ^ 2)

private def flatten {I : Type} [Fintype I] (u : Term X Y I) :
    PiLp 2 (fun _ : AddressPair X × ((X → Y) × (Y × I)) => ℂ) :=
  WithLp.toLp 2 fun ⟨p,H,z,e⟩ => u p H z e

private theorem termNorm_eq {I : Type} [Fintype I] (u : Term X Y I) :
    termNorm u = ‖flatten u‖ / √(Fintype.card Y * Fintype.card (X → Y) : ℝ) := by
  unfold termNorm
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
  rw [Real.sqrt_div (by positivity)]
  simp [flatten, PiLp.norm_eq_of_L2, Fintype.sum_prod_type]

private theorem termNorm_add {I : Type} [Fintype I] (u v : Term X Y I) :
    termNorm (u + v) ≤ termNorm u + termNorm v := by
  rw [termNorm_eq, termNorm_eq, termNorm_eq, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (flatten u) (flatten v)) (Real.sqrt_nonneg _)

/-- The joint amplitude viewed as a function of the two oracle arguments. -/
def kernel {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (cut : ℕ)
    (G H : X → Y) (e : History B n × Q) : ℂ := P.twoOracle init cut G H e.1 e.2

/-- Both finite differences fall on the successor block. -/
def localTerm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (cut : ℕ) :
    Term X Y (History B n × Q) := fun p H z e =>
  mixedDiff (fun G => P.kernel init cut H G e) p H z

/-- The prefix absorbs the first change and the successor block absorbs the second. -/
def crossTerm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (cut : ℕ) (reverse : Bool) :
    Term X Y (History B n × Q) := fun p H z e =>
  let i := if reverse then p.right else p.left
  let both := update (update H p.left z) p.right z
  let once := update H i z
  let f := P.kernel init cut
  f once both e - f H both e - f once once e + f H once e

private def incomingTerm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (cut : ℕ) :
    Term X Y (History B n × Q) := fun p H z e =>
  let both := update (update H p.left z) p.right z
  mixedDiff (fun G => P.kernel init cut G both e) p H z

private def fullTerm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) :
    Term X Y (History B n × Q) := fun p H z e => mixedDiff (fun G => P.run init G e.1 e.2) p H z

private theorem fullTerm_norm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) :
    termNorm (P.fullTerm init) = √(P.moment init) := by
  rw [moment, pairMoment_eq]; rfl

omit [Fintype X] [Fintype Y] in
/-- The pair case of Lemma 4.1 as an identity of indexed amplitude arrays. -/
private theorem split_at_cut {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (cut : ℕ) :
    P.fullTerm init = P.incomingTerm init cut + P.crossTerm init cut false +
      P.crossTerm init cut true + P.localTerm init cut := by
  funext p H z e
  simp [fullTerm, incomingTerm, crossTerm, localTerm, mixedDiff, kernel]
  abel

omit [Fintype X] [Fintype Y] in
private theorem common_continuation {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ)
    (cut : ℕ) (post H : X → Y) (p : AddressPair X) (z : Y) :
    (∑ h, mass (mixedDiff (fun G => P.twoOracle init cut G post h) p H z)) ≤
    ∑ h, mass (mixedDiff (fun G => (P.atCut cut).2.run init G h) p H z) := by
  induction P with
  | start => rfl
  | @step n P O K ih =>
    by_cases hc : cut ≤ n
    · rw [cut_step_le _ _ _ hc]
      apply le_trans _ ih
      let v (h : History B n) := mixedDiff (fun G => P.twoOracle init cut G post h) p H z
      let w (h : History B n) (k : Q) := v h ((O.perm post).symm k)
      have hgate (h : History B n) (b : B) :
          mixedDiff (fun G => (P.step O K).twoOracle init cut G post (h,b)) p H z = K.map b (w h) := by
        simp only [mixedDiff, twoOracle, show ¬ n < cut by omega, ite_false, ← map_sub, ← map_add]
        rfl
      change (∑ hb : History B n × B, _) ≤ _
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun h _ => ?_
      simp_rw [hgate]
      apply (K.trace_le (w h)).trans_eq
      exact (O.perm post).symm.sum_comp (fun k => ‖v h k‖ ^ 2)
    · rw [cut_step_gt _ _ _ hc]
      simp only [twoOracle_before _ _ cut (by omega : n+1 ≤ cut), le_refl]

private theorem incoming_contracts {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (t : ℕ) :
    termNorm (P.incomingTerm init t) ≤ P.progress init t := by
  rw [progress_cut, moment, pairMoment_eq]
  unfold termNorm
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
  have h := common_continuation P init t (update (update H p.left z) p.right z) H p z
  simpa only [Fintype.sum_prod_type, incomingTerm, kernel, mass, mixedDiff, Pi.sub_apply,
    Pi.add_apply] using h

/-- The no-change term contracts. The remaining three terms are precisely the two
single-address cross-cut terms and the term changing both addresses inside the block. -/
theorem growth_at_cut {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (t : ℕ) :
    √(P.moment init) ≤ P.progress init t + termNorm (P.crossTerm init t false) +
      termNorm (P.crossTerm init t true) + termNorm (P.localTerm init t) := by
  rw [← fullTerm_norm, split_at_cut P init t]
  linarith only [termNorm_add (P.incomingTerm init t) (P.crossTerm init t false),
    termNorm_add (P.incomingTerm init t + P.crossTerm init t false) (P.crossTerm init t true),
    termNorm_add (P.incomingTerm init t + P.crossTerm init t false + P.crossTerm init t true)
      (P.localTerm init t), incoming_contracts P init t]

/-- The norm of the multi-change term of Proposition 4.4 inside an actual block. -/
def localChange {T : ℕ} (P : Circuit X Y Q B T) (init : B → Q → ℂ) (t b : ℕ) : ℝ :=
  termNorm ((P.atCut (min T (t+b))).2.localTerm init t)

/-- Sum of the norms of the two position patterns of Proposition 5.1. -/
def crossChange {T : ℕ} (P : Circuit X Y Q B T) (init : B → Q → ℂ) (t b : ℕ) : ℝ :=
  let Z := (P.atCut (min T (t+b))).2
  termNorm (Z.crossTerm init t false) + termNorm (Z.crossTerm init t true)

/-- Eq. (4.2) at the endpoints used in Eq. (5.10), including truncated final blocks. -/
theorem block_grows {T : ℕ} (P : Circuit X Y Q B T) (init : B → Q → ℂ) {t : ℕ} (ht : t ≤ T)
    (b : ℕ) : P.progress init (min T (t+b)) ≤ P.progress init t +
      P.crossChange init t b + P.localChange init t b := by
  let Z := (P.atCut (min T (t+b))).2
  have hcut : Z.atCut t = P.atCut t := nested_cut _ (by omega)
  have hprogress : Z.progress init t = P.progress init t := by rw [progress_cut, progress_cut, hcut]
  rw [progress_cut]
  change √(Z.moment init) ≤ _
  have h := growth_at_cut Z init t
  rw [hprogress] at h
  simpa only [localChange, crossChange, Z, add_assoc] using h

end Circuit
end
end Collision
