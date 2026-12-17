module

public import Collision.MaskedEffect
public import Collision.MaskEnergy

/-! From the pair-indexed masked difference to normalized hidden-label tests.
The exceptional outside tables are paid for using the contraction of each
label test and the total input mass, uniformly over the mask. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset PartialCompression
open scoped BigOperators Classical
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B] {t b : ℕ}

omit [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq B] in
private theorem prefixDelta_sq {t : ℕ} (L : Circuit X Y Q B t) (init : B → Q → ℂ)
    (H : X → Y) (j : X) (a : Y) (h : History B t) :
    ‖L.prefixDelta init H j a h‖^2 = mass (L.run init (update H j a) h - L.run init H h) := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

omit [Fintype Y] [Nonempty Y] in
private theorem delta_row (D : Circuit X Y Q B b) (κ : B) (y : Y) (H : X → Y) (v : Register Q) :
    ∑ i, ‖D.deltaOp κ i y H v‖^2 ≤ 4*(b:ℝ)^2 * ‖v‖^2 := by
  simpa only [deltaOp_mass, changeEnergy, difference, seed_mass] using D.fixedProposals (seed κ v) H (fun _ => y)

/-- A direct bound suffices for short blocks, where the normalized threshold exceeds one. -/
theorem crossEnergy_crude (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hm : ∑ k, mass (init k) ≤ 1) :
    L.crossEnergy init (fun p => D.deltaOp κ p.right) ≤ 16*(b:ℝ)^2*t := by
  let f (j i : X) (H : X→Y) (a : Y) (h : History B t) :=
    ‖D.deltaOp κ i (H j) H (L.prefixDelta init H j a h)‖^2
  let F (j i : X) := 𝔼 H, 𝔼 a, ∑ h, f j i H a h
  change (∑ p : AddressPair X, F p.left p.right) ≤ _
  apply (Query.sum_pairs_le F (fun j i => by dsimp [F,f]; positivity)).trans
  have row (j : X) : ∑ i, F j i ≤ 4*(b:ℝ)^2*(𝔼 H, 𝔼 a, ∑ h, ‖L.prefixDelta init H j a h‖^2) := by
    simp only [F, ← expect_sum_comm, mul_expect, mul_sum]
    apply expect_le_expect; intro H _
    apply expect_le_expect; intro a _
    rw [sum_comm]
    exact sum_le_sum fun h _ => delta_row D κ _ _ _
  apply (sum_le_sum (fun j _ => row j)).trans
  simp only [← mul_sum, prefixDelta_sq]
  change 4*(b:ℝ)^2* influence (fun H => L.run init H) ≤ _
  have hi := (L.influence_le init).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*(b:ℝ)^2)]

omit [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq B] in
private theorem prefixDelta_mass (L : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hm : ∑ k, mass (init k) ≤ 1) (H : X → Y) (j : X) (a : Y) :
    ∑ h, ‖L.prefixDelta init H j a h‖^2 ≤ 4 := by
  let v (G : X → Y) (h : History B t) : Register Q := WithLp.toLp 2 (L.run init G h)
  have m (G : X → Y) : ∑ h, ‖v G h‖^2 ≤ 1 := by
    simpa only [v, PiLp.norm_sq_eq_of_L2, mass] using (L.run_mass_le init G).trans hm
  have e (h : History B t) : L.prefixDelta init H j a h = v (update H j a) h - v H h := rfl
  simp only [e]
  have z := sum_le_sum (s := univ) (fun h _ => norm_sub_sq_bound (v (update H j a) h) (v H h))
  rw [← mul_sum, sum_add_distrib] at z
  linarith only [z,m H,m (update H j a)]

omit [Nonempty Y] in
/-- Sum over the suffix address to stack the operators in the normalized fixed-label map. -/
theorem masked_pairs_to_rows (L : Circuit X Y Q B t) (P : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (U : Finset X) (hb : 0 < b) :
    (∑ p : AddressPair X, if p.left ∈ U then
       𝔼 H, 𝔼 a, ∑ h, ‖P.deltaOp κ p.right (H p.left) H (L.prefixDelta init H p.left a h)‖^2 else 0) ≤
    4*(b:ℝ)^2 * ∑ j ∈ U, 𝔼 H, 𝔼 a, ∑ h, ‖P.labelMap κ H (H j) (L.prefixDelta init H j a h)‖^2 := by
  let f (j i : X) := 𝔼 H, 𝔼 a, ∑ h, ‖P.deltaOp κ i (H j) H (L.prefixDelta init H j a h)‖^2
  let F (j i : X) := if j ∈ U then f j i else 0
  apply (Query.sum_pairs_le F (fun j i => by dsimp [F,f]; split <;> positivity)).trans_eq
  simp only [F, ← ite_sum_zero, sum_ite_mem, univ_inter, mul_sum, mul_expect]
  apply sum_congr rfl
  intro j _
  simp only [f, ← expect_sum_comm]
  apply expect_congr rfl; intro H _
  apply expect_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro h _
  rw [labelMap_sq, mul_div_cancel₀ _ (by positivity)]

/-- On exceptional oracles the sum over hidden addresses costs at most four
units per address. This estimate holds even when the input depends on the oracle. -/
theorem split_bad_oracles (L : Circuit X Y Q B t) (P : Circuit X Y Q B b)
    (κ : B) (init : B → Q → ℂ) (hm : ∑ k, mass (init k) ≤ 1) (U : Finset X)
    (good : (X → Y) → Prop) (A : (X→Y) → Y → Register Q →L[ℂ] Register (X × History B b × Q))
    (agrees : ∀ H, good H → ∀ y, A H y = P.labelMap κ H y) (ε : ℝ)
    (tail : (𝔼 H, if good H then (0:ℝ) else 1) ≤ ε) :
    (∑ j ∈ U, 𝔼 H, 𝔼 a, ∑ h, ‖P.labelMap κ H (H j) (L.prefixDelta init H j a h)‖^2) ≤
    (∑ j ∈ U, 𝔼 H, 𝔼 a, ∑ h, ‖A H (H j) (L.prefixDelta init H j a h)‖^2) +
      4*(Fintype.card X:ℝ)*ε := by
  let flag (H : X → Y) : ℝ := if good H then 0 else 1
  have each (j : X) (H : X → Y) (a : Y) :
      (∑ h, ‖P.labelMap κ H (H j) (L.prefixDelta init H j a h)‖^2) ≤
      (∑ h, ‖A H (H j) (L.prefixDelta init H j a h)‖^2) + 4*flag H := by
    by_cases hg : good H
    · simp [agrees H hg, flag, hg]
    · have z := (sum_le_sum (s := univ) fun h _ => P.labelMap_sq_le κ H (H j) (L.prefixDelta init H j a h)).trans
          (prefixDelta_mass L init hm H j a)
      simp only [flag, hg, ite_false, mul_one]
      exact z.trans (le_add_of_nonneg_left (by positivity))
  have e := sum_le_sum (s := U) fun j _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun a _ => each j H a
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, sum_add_distrib,
    sum_const, nsmul_eq_mul] at e
  apply e.trans
  apply add_le_add_right
  have hc : (U.card:ℝ) ≤ Fintype.card X := by exact_mod_cast U.card_le_univ
  have hn : 0 ≤ 𝔼 H, flag H := expect_nonneg fun H _ => by dsimp [flag]; split <;> positivity
  calc _ ≤ (Fintype.card X:ℝ)*(4*𝔼 H, flag H) := mul_le_mul_of_nonneg_right hc (by positivity)
       _ = 4*(Fintype.card X:ℝ)*(𝔼 H, flag H) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left tail (by positivity)

end
end Collision.Circuit
