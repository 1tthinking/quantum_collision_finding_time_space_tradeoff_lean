module

public import Collision.MarkedQuery

/-! Lemma 5.2. A common proposal table is crucial here: the marked circuit is
independent of the address `j` that is erased. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset MarkedQuery
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]

private theorem sum_energy {I : Type} (s : Finset I) (f : I → ℂ) :
    ‖∑ r ∈ s, f r‖^2 ≤ s.card * ∑ r ∈ s, ‖f r‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  exact h.trans (by simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) (fun r => ‖f r‖))

/-- Removing every visit to `j` from the single-change block costs at most `4b³`
in squared norm, summed over all forbidden addresses `j` and changes `i`.
Dividing each single change by `2b` gives precisely the bound `b` in (5.3). -/
theorem revisit_cost {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (H : X → Y) (Z : X → Y) :
    (∑ j, ∑ i, ∑ h, mass ((P.run init (update H i (Z i)) h - P.run init H h) -
      ((P.avoid j).run init (update H i (Z i)) h - (P.avoid j).run init H h))) ≤
        4 * (n:ℝ)^3 * ∑ k, mass (init k) := by
  let d (r : ℕ) (j i : X) (h : History B n) (q : Q) :=
    row r H Z P init h (some i) q - row r H Z (P.avoid j) init h (some i) q
  have telescope' (j i : X) (h : History B n) (q : Q) :
      ((P.run init (update H i (Z i)) h - P.run init H h) -
       ((P.avoid j).run init (update H i (Z i)) h - (P.avoid j).run init H h)) q =
      2 * ∑ r ∈ range n, d r j i h q := by
    have ha := congrFun (telescope H Z P init h i) q
    have hb := congrFun (telescope H Z (P.avoid j) init h i) q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha hb
    simp only [d, sum_sub_distrib, Pi.sub_apply] at *
    rw [ha, hb]; ring
  have pointwise (j i : X) (h : History B n) (q : Q) :
      ‖((P.run init (update H i (Z i)) h - P.run init H h) -
       ((P.avoid j).run init (update H i (Z i)) h - (P.avoid j).run init H h)) q‖^2 ≤
      4 * n * ∑ r ∈ range n, ‖d r j i h q‖^2 := by
    rw [telescope', norm_mul, mul_pow]
    have h := sum_energy (range n) (fun r => d r j i h q)
    rw [card_range] at h
    norm_num; linarith only [h]
  have slot (r : ℕ) : ∑ j, ∑ i, ∑ h, ∑ q, ‖d r j i h q‖^2 ≤ n * ∑ k, mass (init k) := by
    let P' := circuit r H Z P
    let u := input (X := X) init
    let G : X → Unit := fun _ => ()
    let terms (j : X) (h : History B n) (a : Option X) (q : Q) :=
      ‖P'.run u G h (a,q) - (P'.avoid j).run u G h (a,q)‖^2
    have he (j i : X) (h : History B n) (q : Q) : ‖d r j i h q‖^2 = terms j h (some i) q := by
      simp [d, terms, row, P', u, G, circuit_avoid]
    simp_rw [he]
    apply le_trans _ (by simpa only [u, input_mass] using P'.erasure_cost u G)
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun h _ => ?_
    simp only [mass, Fintype.sum_prod_type, Fintype.sum_option, Pi.sub_apply]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ j, ∑ i, ∑ h, ∑ q, 4*n*∑ r ∈ range n, ‖d r j i h q‖^2 := sum_le_sum fun j _ =>
      sum_le_sum fun i _ => sum_le_sum fun h _ => sum_le_sum fun q _ => pointwise j i h q
    _ = 4*n * ∑ r ∈ range n, ∑ j, ∑ i, ∑ h, ∑ q, ‖d r j i h q‖^2 := by
      simp_rw [← mul_sum]
      congr 1
      simp_rw [sum_comm (s := univ) (t := range n)]
    _ ≤ 4*n * ∑ _r ∈ range n, ((n:ℝ) * ∑ k, mass (init k)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => slot r) (by positivity)
    _ = _ := by simp; ring

end
end Collision.Circuit
