module

public import Collision.DiagonalBlockProduct

/-! # Centered progress through a block
The inequality (P1) at a real circuit cut. The three state-dependent costs
are exact sums on the prefix histories, without maximization over input vectors.
The factor 2b in the normalized tests is included in the amplitude definitions. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {t b : ℕ}

omit [DecidableEq X] in
theorem diagSegment_mass (D : Circuit X Y Q B b) (H : X → Y) (v : Q → ℂ) :
    ∑ e, mass (D.runSegment v H e) ≤ mass v := by
  induction D with
  | start => change ∑ _e : PUnit, mass v ≤ _; simp
  | @step b D O K ih =>
    change (∑ u : Outcomes B b × B, mass (K.map u.2 (shiftAt O H (D.runSegment v H u.1)))) ≤ _
    rw [Fintype.sum_prod_type]
    apply (sum_le_sum (fun e _ => K.trace_le (shiftAt O H (D.runSegment v H e)))).trans
    simpa only [shift_mass] using ih

variable [Fintype X] [Fintype Y]

set_option maxHeartbeats 800000 in
theorem diagIncoming_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    diagArrayNorm (L.diagIncoming D init) ≤ L.diagonal init := by
  rw [diagonal_eq]
  unfold diagArrayNorm
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun h _ => ?_
  exact D.diagSegment_mass (update (update H p.left z) p.right z)
    (diagVec (fun G => L.run init G h) p H z)

theorem diagFinal_norm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    (L.append D).diagonal init = diagArrayNorm (L.diagFinal D init) := by
  have he (G : X → Y) (e : History B (t+b)) :
      (L.append D).run init G e = D.runSegment (L.run init G (splitHistory B t b e).1) G
        (splitHistory B t b e).2 :=
    (congrFun ((L.append D).twoOracle_same init t G) e).symm.trans
      (L.append_twoOracle D init G G e)
  rw [diagonal_eq]
  unfold diagArrayNorm
  apply congrArg (fun x : ℝ => √(x/2))
  refine sum_congr rfl fun p _ => expect_congr rfl fun H _ => expect_congr rfl fun z _ => ?_
  simp only [he]
  exact (splitHistory B t b).sum_comp (fun u => mass (L.diagFinal D init p H z u))

variable [DecidableEq B] [Nonempty Y]

/-- A block of b queries increases the centered amplitude by the sum of
the hidden, revisit, and local contributions in (P1). -/
theorem diagonal_append (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hinit : ∑ k, mass (init k) ≤ 1) :
    (L.append D).diagonal init ≤ L.diagonal init +
      √(2 * L.diagX D κ init) + √(2 * L.diagA D init) + √(8 * (b:ℝ)^3) +
      2 * ∑ r ∈ range b, (√(L.diagLoad (D.atCut r).2 init) + √(r:ℝ)) := by
  rw [diagFinal_norm, diagFinal_eq L D κ, sum_add_distrib, mul_add 2]
  rw [add_comm (2 * ∑ r ∈ range b, √(L.diagLoad (D.atCut r).2 init)), ← add_assoc]
  refine (diagArrayNorm_sub _ _).trans (add_le_add ?_ ((diagAvg_le _).trans (L.diagLocal_le D init)))
  refine (diagArrayNorm_add _ _).trans (add_le_add ?_ ((diagAvg_le _).trans (L.diagBeforePair_le D κ init hinit)))
  refine (diagArrayNorm_sub _ _).trans (add_le_add ?_ ((diagAvg_le _).trans (L.diagRTerm_le D κ init hinit)))
  refine (diagArrayNorm_add _ _).trans (add_le_add ?_ ((diagAvg_le _).trans (L.diagATerm_le D init)))
  exact (diagArrayNorm_add _ _).trans
    (add_le_add (L.diagIncoming_le D init) ((diagAvg_le _).trans (L.diagXTerm_le D κ init)))

end
end Collision.Circuit
