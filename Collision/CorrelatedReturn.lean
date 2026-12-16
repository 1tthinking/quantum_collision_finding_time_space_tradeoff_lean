module
public import Collision.ReturnLift
public import Collision.ReturnBound
/-! Correlated revisit costs after lifting the two return tests to an operator-norm
bound. All inaccessible input histories are included in the final estimate. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

private theorem coeff_bound {b m d : ℕ} (hb : 0 < b) (hm : 0 < m) (hd : d ≤ m*(2*b+1)) :
    (8*(b:ℝ)^3 + 256*b^2*(b+2*d)) + 32*b^2*d ≤ 2000*(b:ℝ)^3*m := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (d:ℝ) ≤ (m:ℝ)*(2*b+1) := by exact_mod_cast hd
  have hdim : (d:ℝ) ≤ 3*(b:ℝ)*m := by
    nlinarith only [hd', mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (m:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_left hdim (by positivity : 0 ≤ 544*(b:ℝ)^2),
    mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 264*(b:ℝ)^3),
    mul_nonneg (by positivity : 0 ≤ 104*(b:ℝ)^3) (Nat.cast_nonneg m (α:=ℝ))]

private theorem return_tails {b m : ℕ} (P : Circuit X Y Q B b) (κ : B)
    (det : P.ReturnDet κ) (hb : 0 < b) (hm : 0 < m) :
    let γ := 2*(4000*(b:ℝ)^3*m)
    let ε := Fintype.card Q / (2:ℝ)^(2*m)
    (𝔼 H, if γ < ‖P.returnEffect0 κ H‖ then (1:ℝ) else 0) ≤ ε ∧
    (𝔼 H, if γ < ‖P.returnEffect1 κ H‖ then (1:ℝ) else 0) ≤ ε := by
  dsimp only
  constructor
  · apply effect_tail hm _ (P.returnEffect0_positive κ) (P.returnEffect0_degree κ) (by positivity)
    intro g hg
    apply (P.return0_bound κ det g hg).trans
    apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ => sq_nonneg _)
    have hd : m*(2*b) ≤ m*(2*b+1) := by gcongr; omega
    have h := coeff_bound hb hm hd
    nlinarith only [h, mul_nonneg (by positivity : 0 ≤ 32*(b:ℝ)^2) (Nat.cast_nonneg (m*(2*b)) (α:=ℝ)),
      mul_nonneg (by positivity : 0 ≤ 2000*(b:ℝ)^3) (Nat.cast_nonneg m (α:=ℝ))]
  · apply effect_tail hm _ (P.returnEffect1_positive κ) (P.returnEffect1_degree κ) (by positivity)
    intro g hg
    have h0 := P.return0_bound κ det g hg
    have h1 := P.return1_vs_return0 κ g
    have hi := Degree.influence_of_degree hg
    have hcoef := coeff_bound hb hm (le_rfl (a := m*(2*b+1)))
    have he : 0 ≤ Degree.energy g := expect_nonneg fun _ _ => sq_nonneg _
    nlinarith only [h1, h0, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 16*(b:ℝ)^2),
      mul_le_mul_of_nonneg_right hcoef he]

omit [Nonempty Y] in
private theorem swap_resampling (j : X) (f : (X → Y) → Y → ℝ) :
    (𝔼 H, 𝔼 a, f (update H j a) (H j)) = 𝔼 H, 𝔼 a, f H a := by
  let e : (X → Y) × Y ≃ (X → Y) × Y :=
    ⟨fun (H,a) => (update H j a,H j), fun (H,a) => (update H j a,H j),
      by rintro ⟨H,z⟩; simp, by rintro ⟨H,z⟩; simp⟩
  have split (q : (X → Y) × Y → ℝ) : (𝔼 p, q p) = 𝔼 H, 𝔼 a, q (H,a) := by
    simpa only [univ_product_univ] using expect_product univ univ q
  calc _ = 𝔼 p : (X → Y) × Y, f (e p).1 (e p).2 := (split _).symm
       _ = 𝔼 p : (X → Y) × Y, f p.1 p.2 := Fintype.expect_equiv e _ _ fun _ => rfl
       _ = _ := split _

private theorem correlated_split {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (g : (X → Y) → Register Q) :
    (∑ p : AddressPair X, 𝔼 H, 𝔼 a, ‖P.returnOp κ p (H p.left) H (g (update H p.left a)-g H)‖^2) ≤
    2*((𝔼 H, (inner ℂ (P.returnEffect0 κ H (g H)) (g H)).re) +
       (𝔼 H, (inner ℂ (P.returnEffect1 κ H (g H)) (g H)).re)) := by
  let R (p : AddressPair X) (H : X → Y) := P.returnOp κ p (H p.left) H
  have hs (p : AddressPair X) :
      (𝔼 H, 𝔼 a, ‖R p H (g (update H p.left a))‖^2) =
        (𝔼 H, 𝔼 a, ‖P.returnOp κ p a (update H p.left a) (g H)‖^2) := by
    simpa only [R, update_idem, update_eq_self, update_self] using (swap_resampling p.left
      (fun H a => ‖R p H (g (update H p.left a))‖^2)).symm
  have pt (p : AddressPair X) (H : X → Y) (a : Y) :
      ‖R p H (g (update H p.left a)-g H)‖^2 ≤ 2*(‖R p H (g (update H p.left a))‖^2 + ‖R p H (g H)‖^2) := by
    rw [map_sub]
    exact norm_sub_sq_bound _ _
  have h := sum_le_sum (s := univ) fun p _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun a _ => pt p H a
  simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, ← mul_sum, sum_add_distrib, hs] at h
  simpa only [returnEffect0_quad, returnEffect1_quad, expect_sum_comm, R] using h

omit [Fintype Y] [Nonempty Y] in
/-- The deterministic revisit bound of Lemma 5.2 applies to these exact branch maps. -/
theorem return_det {b : ℕ} (P : Circuit X Y Q B b) (κ : B) : P.ReturnDet κ := by
  intro H z v
  let f (j i : X) := ∑ h, mass (P.difference (seed κ v) H z i h - (P.avoid j).difference (seed κ v) H z i h)
  have eq (p : AddressPair X) : ‖P.returnOp κ p z H v‖^2 = f p.left p.right := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    rfl
  simp only [eq]
  refine (Query.sum_pairs_le f (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  simpa only [f, difference, seed_mass] using P.revisit_cost (seed κ v) H (fun _ => z)

private theorem return_big {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (v : Register Q) :
    let W := 16*(b:ℝ)^2 * Fintype.card X * ‖v‖^2
    (inner ℂ (P.returnEffect0 κ H v) v).re ≤ W ∧
    (inner ℂ (P.returnEffect1 κ H v) v).re ≤ W := by
  rw [returnEffect0_quad, returnEffect1_quad, ← expect_sum_comm]
  dsimp only
  constructor
  · apply expect_le univ_nonempty
    intro a _
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
      P.return_row κ (fun j => update H j a) (fun _ => a) (fun _ => v)
  · simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using P.return_row κ (fun _ => H) H (fun _ => v)

private theorem exceptional_cost {I : Type} [Fintype I] (K : (X → Y) → Register Q →L[ℂ] Register Q)
    (g : (X → Y) → I → Register Q) (hg : ∀ H, ∑ h, ‖g H h‖^2 ≤ 1) {γ W ε : ℝ}
    (hγ : 0 ≤ γ) (hW : 0 ≤ W) (bound : ∀ H v, (inner ℂ (K H v) v).re ≤ W*‖v‖^2)
    (tail : (𝔼 H, if γ < ‖K H‖ then (1:ℝ) else 0) ≤ ε) :
    (𝔼 H, ∑ h, (inner ℂ (K H (g H h)) (g H h)).re) ≤ γ+W*ε := by
  let flag (H : X → Y) : ℝ := if γ < ‖K H‖ then 1 else 0
  have pt (H : X → Y) :
      ∑ h, (inner ℂ (K H (g H h)) (g H h)).re ≤ γ + W*flag H := by
    by_cases hb : γ < ‖K H‖
    · simp only [flag, ite_eq_left hb, mul_one]
      have z := sum_le_sum (s := univ) fun h _ => bound H (g H h)
      rw [← mul_sum] at z
      linarith only [z, mul_le_mul_of_nonneg_left (hg H) hW, hγ]
    · simp only [flag, ite_eq_right hb, mul_zero, add_zero]
      have per (v : Register Q) : (inner ℂ (K H v) v).re ≤ γ * ‖v‖^2 := by
        calc _ ≤ ‖inner ℂ (K H v) v‖ := Complex.re_le_norm _
             _ ≤ ‖K H v‖ * ‖v‖ := norm_inner_le_norm _ _
             _ ≤ (γ*‖v‖)*‖v‖ := by
               gcongr
               exact ((K H).le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_of_not_gt hb) (norm_nonneg _))
             _ = _ := by ring
      have z := sum_le_sum (s := univ) fun h _ => per (g H h)
      rw [← mul_sum] at z
      linarith only [z, mul_le_mul_of_nonneg_left (hg H) hγ]
  have h := expect_le_expect (s := univ) fun H _ => pt H
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left tail hW) _)

omit [DecidableEq X] in
private theorem dimension_cost (S : ℕ) (hd : Fintype.card Q ≤ 2^S) :
    (Fintype.card X : ℝ) * Fintype.card Q /
      (2:ℝ)^(2*(1+S+Nat.clog 2 (2*Fintype.card X))) ≤ 1 := by
  have hx : Fintype.card X ≤ 2^(Nat.clog 2 (2*Fintype.card X)) :=
    (by omega : Fintype.card X ≤ 2*Fintype.card X).trans (Nat.le_pow_clog (by decide) _)
  have h := Nat.mul_le_mul hx hd
  rw [← pow_add] at h
  have hh : Fintype.card X * Fintype.card Q ≤ 2^(2*(1+S+Nat.clog 2 (2*Fintype.card X))) :=
    h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hh

/-- Lemma 5.3 for a collision. The return difference is unnormalized, so its
squared bound includes the `4b²` removed in the paper's definition of `Bᵢ`. -/
theorem correlated_revisit {b t S : ℕ} (P : Circuit X Y Q B b) (κ : B) (L : Circuit X Y Q B t)
    (init : B → Q → ℂ) (hmass : ∑ k, mass (init k) ≤ 1) (hb : 0 < b) (hd : Fintype.card Q ≤ 2^S) :
    (∑ p : AddressPair X, 𝔼 H, 𝔼 a, ∑ h : History B t,
      ‖P.returnOp κ p (H p.left) H (WithLp.toLp 2 (L.run init (update H p.left a) h - L.run init H h))‖^2) ≤
      32768*(b:ℝ)^3*(1+S+Nat.clog 2 (2*Fintype.card X) : ℕ) := by
  let m := 1+S+Nat.clog 2 (2*Fintype.card X)
  have hm : 0 < m := by dsimp [m]; omega
  let g (H : X → Y) (h : History B t) : Register Q := WithLp.toLp 2 (L.run init H h)
  let Γ : ℝ := 2*(4000*(b:ℝ)^3*m)
  let W : ℝ := 16*(b:ℝ)^2*Fintype.card X
  let ε : ℝ := Fintype.card Q / (2:ℝ)^(2*m)
  have hg (H : X → Y) : ∑ h, ‖g H h‖^2 ≤ 1 := by
    simpa only [g, PiLp.norm_sq_eq_of_L2, mass] using (L.run_mass_le init H).trans hmass
  have tails := P.return_tails κ (P.return_det κ) hb hm
  have h0 := exceptional_cost (P.returnEffect0 κ) g hg (γ := Γ) (W := W) (ε := ε)
    (by dsimp [Γ]; positivity) (by dsimp [W]; positivity) (fun H v => (P.return_big κ H v).1) tails.1
  have h1 := exceptional_cost (P.returnEffect1 κ) g hg (γ := Γ) (W := W) (ε := ε)
    (by dsimp [Γ]; positivity) (by dsimp [W]; positivity) (fun H v => (P.return_big κ H v).2) tails.2
  have h := sum_le_sum (s := univ) fun h _ => P.correlated_split κ (fun H => g H h)
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm] at h
  simp only [expect_sum_comm] at h0 h1 ⊢
  have hc : W*ε ≤ 16*(b:ℝ)^2 := by
    have aux := dimension_cost (X:=X) (Q:=Q) S hd
    dsimp [W, ε, m]
    convert mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 16*(b:ℝ)^2) using 1 <;> ring
  have hbm : (b:ℝ)^2 ≤ (b:ℝ)^3*m := by
    have h₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
    have h₂ : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (b:ℝ)^2),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (b:ℝ)^3)]
  change _ ≤ 32768*(b:ℝ)^3*m
  apply h.trans
  dsimp only [Γ] at *
  nlinarith only [h0, h1, hc, hbm, mul_nonneg (by positivity : 0 ≤ (b:ℝ)^3) (Nat.cast_nonneg m (α:=ℝ))]

end
end Collision.Circuit
