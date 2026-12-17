module

public import Collision.BlockTail
public import Collision.Segments

/-! # Two changes inside a block (Proposition 4.4, k = 2)

Apply the trace bound on the accessible query register. The prefix may be correlated
with the oracle and entangled with its old history. The bound on the operator norm
holds simultaneously for all incoming branch vectors, so the sum of their masses
costs at most one. -/

@[expose] public section
namespace Collision.Circuit
open Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B]

private theorem append_bound {t b m : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (hn : ∑ k, mass (init k) ≤ 1) (hm : 0 < m) :
    termNorm ((L.append D).localTerm init t)^2 ≤ 256 * (b:ℝ)^2 * ((b:ℝ) + 4*m*b) +
      16 * (Fintype.card X:ℝ)^2 * Fintype.card Q / (2:ℝ)^(2*m) := by
  classical
  rw [local_append]
  by_cases hB : Nonempty B
  · let κ := Classical.choice hB
    let a : ℝ := 2*(128*(b:ℝ)^2*(b+4*m*b))
    let crude : ℝ := 16*(Fintype.card X:ℝ)^2
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hc : 0 ≤ crude := by dsimp [crude]; positivity
    let bad (H : X → Y) : ℝ := if a < ‖D.testEffect κ H‖ then 1 else 0
    have ht := D.testEffect_tail κ hm
    change (𝔼 H, bad H) ≤ Fintype.card Q / (2:ℝ)^(2*m) at ht
    have mass_bound (H : X → Y) : ∑ h, mass (L.run init H h) ≤ 1 := (L.run_mass_le init H).trans hn
    have pointwise (H : X → Y) : (∑ h, D.localValue H (L.run init H h)) ≤ a + crude * bad H := by
      by_cases hx : a < ‖D.testEffect κ H‖
      · simp only [bad, hx, ite_true, mul_one]
        apply (sum_le_sum fun h _ => D.localValue_crude H (L.run init H h)).trans
        rw [← mul_sum]
        change crude * _ ≤ _
        linarith only [ha, mul_le_mul_of_nonneg_left (mass_bound H) hc]
      · simp only [bad, hx, ite_false, mul_zero, add_zero]
        apply (sum_le_sum fun h _ => D.localValue_opNorm κ H (L.run init H h)).trans
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (mass_bound H) (norm_nonneg _)).trans (by simpa using le_of_not_gt hx)
    have h := expect_le_expect (s := univ) (fun H _ => pointwise H)
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
    apply h.trans
    calc
      _ ≤ a + crude * (Fintype.card Q / (2:ℝ)^(2*m)) := by gcongr
      _ = _ := by dsimp [a, crude]; ring
  · let _ : IsEmpty (History B t) := ⟨fun h => hB ⟨(splitInitial B t h).1⟩⟩
    simp only [univ_eq_empty, sum_empty, Fintype.expect_const]
    positivity

/-- The actual multi-change contribution for any cut and any positive trace order.
The denominator of the exceptional term accounts for the accessible dimension. -/
theorem localChange_sq_le {T : ℕ} (P : Circuit X Y Q B T) (init : B → Q → ℂ)
    (hn : ∑ k, mass (init k) ≤ 1) {t : ℕ} (ht : t ≤ T) (b : ℕ) {m : ℕ} (hm : 0 < m) :
    (P.localChange init t b)^2 ≤ 256 * (b:ℝ)^2 * ((b:ℝ) + 4*m*b) +
      16 * (Fintype.card X:ℝ)^2 * Fintype.card Q / (2:ℝ)^(2*m) := by
  let E := P.atCut (min T (t+b))
  have hlen : E.1 = min T (t+b) := by rw [show E.1 = min (min T (t+b)) T from atCut_length ..]; omega
  obtain ⟨d,L,D,hs⟩ := E.2.split_exists t (by omega)
  have hd : d ≤ b := by
    have h := congrArg Sigma.fst hs
    change E.1 = t+d at h
    omega
  let F (e : (n : ℕ) × Circuit X Y Q B n) := termNorm (e.2.localTerm init t)^2
  change F E ≤ _
  have heq : E = ⟨t+d, L.append D⟩ := hs
  calc F E = F ⟨t+d, L.append D⟩ := congrArg F heq
       _ ≤ 256 * (d:ℝ)^2 * ((d:ℝ) + 4*m*d) +
          16 * (Fintype.card X:ℝ)^2 * Fintype.card Q / (2:ℝ)^(2*m) := append_bound L D init hn hm
       _ ≤ _ := by gcongr


end
end Collision.Circuit
