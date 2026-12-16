module
public import Collision.ReturnOperator
/-! The correlated revisit cost in Lemma 5.3. Swapping an oracle entry with a
fresh proposal creates a first-order resampling cost on the incoming test vector. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

theorem norm_sub_sq_bound {V : Type*} [SeminormedAddCommGroup V] (u v : V) :
    ‖u-v‖ ^ 2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2,
    sq_nonneg (‖u‖ - ‖v‖)]

private theorem compare_sq {V : Type*} [SeminormedAddCommGroup V] (u v : V) :
    ‖u‖^2 ≤ 2*(‖v‖^2 + ‖u-v‖^2) := by
  simpa [norm_sub_rev u v] using norm_sub_sq_bound v (v-u)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem deltaOp_mass {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (i : X) (z : Y) (H : X → Y)
    (v : Register Q) : ‖P.deltaOp κ i z H v‖^2 = ∑ h, mass (P.difference (seed κ v) H z i h) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

omit [Fintype Y] [Nonempty Y] in
private theorem sum_deltaOp {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (z : Y) (H : X → Y)
    (v : Register Q) : ∑ i, ‖P.deltaOp κ i z H v‖^2 ≤ 4*(b:ℝ)^2 * ‖v‖^2 := by
  have h := P.fixedProposals (seed κ v) H (fun _ => z)
  simpa only [deltaOp_mass, changeEnergy, difference, seed_mass] using h

omit [Fintype Y] [Nonempty Y] in
/-- Apply a different input in each avoided-address sector. This estimate is
pointwise and holds for arbitrary oracle and label choices in each sector. -/
theorem return_row {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (G : X → X → Y)
    (z : X → Y) (v : X → Register Q) :
    ∑ p : AddressPair X, ‖P.returnOp κ p (z p.left) (G p.left) (v p.left)‖^2 ≤
      16*(b:ℝ)^2 * ∑ j, ‖v j‖^2 := by
  let f (j i : X) := 2*(‖P.deltaOp κ i (z j) (G j) (v j)‖^2 +
    ‖(P.avoid j).deltaOp κ i (z j) (G j) (v j)‖^2)
  calc
    _ ≤ ∑ p : AddressPair X, f p.left p.right :=
      sum_le_sum fun p _ => norm_sub_sq_bound _ _
    _ ≤ ∑ j, ∑ i, f j i := Query.sum_pairs_le f (fun _ _ => by dsimp [f]; positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      simp only [f, ← mul_sum, sum_add_distrib]
      linarith only [P.sum_deltaOp κ (z j) (G j) (v j), (P.avoid j).sum_deltaOp κ (z j) (G j) (v j)]

/-- The fixed-oracle estimate of Lemma 5.2 in the equal-proposal case. -/
def ReturnDet {b : ℕ} (P : Circuit X Y Q B b) (κ : B) : Prop :=
  ∀ H z v, ∑ p : AddressPair X, ‖P.returnOp κ p z H v‖^2 ≤ 4*(b:ℝ)^3 * ‖v‖^2

/-- Low-degree quadratic-form bound for the reprogrammed return test,
using a fixed-proposal estimate and the two-change local moment. -/
theorem return0_bound {b d : ℕ} (P : Circuit X Y Q B b) (κ : B) (det : P.ReturnDet κ)
    (g : (X → Y) → Register Q) (hg : g ∈ Degree.atMost X Y _ d) :
    (𝔼 H, (inner ℂ (P.returnEffect0 κ H (g H)) (g H)).re) ≤
      (8*(b:ℝ)^3 + 256*b^2*(b+2*d)) * Degree.energy g := by
  let A H z (p : AddressPair X) := P.returnOp κ p z (update H p.left z) (g H)
  let C H z (p : AddressPair X) := P.returnOp κ p z H (g H)
  have point (H : X → Y) (z : Y) :
      ∑ p : AddressPair X, ‖A H z p‖^2 ≤
        2*(4*(b:ℝ)^3*‖g H‖^2 + ∑ p, P.atPair (seed κ (g H)) H z p) := by
    have h := sum_le_sum (s := univ) fun p _ => compare_sq (A H z p) (C H z p)
    simp only [← mul_sum, sum_add_distrib, A, C, return_update] at h
    exact h.trans (by gcongr; exact det H z (g H))
  simp_rw [P.returnEffect0_quad, ← expect_sum_comm]
  have h := expect_le_expect (s := univ) fun H _ => expect_le_expect (s := univ) fun z _ => point H z
  have hf := P.frozenMoment_le (fun H => seed κ (g H))
  rw [seed_energy, seed_influence] at hf
  have hi := Degree.influence_of_degree hg
  apply h.trans
  simp only [← mul_expect, expect_add_distrib, Fintype.expect_const]
  change 2*(4*(b:ℝ)^3*Degree.energy g + P.frozenMoment (fun H => seed κ (g H))) ≤ _
  nlinarith only [hf, mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 128*(b:ℝ)^2)]

/-- Unfreezing the incoming vector costs at most its total influence times
the pointwise change bound for one fixed avoided address. -/
theorem return1_vs_return0 {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (g : (X → Y) → Register Q) :
    (𝔼 H, (inner ℂ (P.returnEffect1 κ H (g H)) (g H)).re) ≤
      2*((𝔼 H, (inner ℂ (P.returnEffect0 κ H (g H)) (g H)).re) +
        16*(b:ℝ)^2*(∑ j, 𝔼 H, 𝔼 a, ‖g (update H j a)-g H‖^2)) := by
  let G (H : X → Y) (a : Y) (j : X) := update H j a
  let L H a (p : AddressPair X) := P.returnOp κ p a (G H a p.left)
  have point (H : X → Y) (a : Y) :
      ∑ p : AddressPair X, ‖L H a p (g (G H a p.left))‖^2 ≤
        2*((∑ p, ‖L H a p (g H)‖^2) + 16*(b:ℝ)^2*∑ j, ‖g (G H a j)-g H‖^2) := by
    have h := sum_le_sum (s := univ) fun p _ => compare_sq (L H a p (g (G H a p.left))) (L H a p (g H))
    simp only [← mul_sum, sum_add_distrib, ← map_sub] at h
    exact h.trans (by gcongr; exact P.return_row κ (G H a) (fun _ => a) (fun j => g (G H a j)-g H))
  have reindex (p : AddressPair X) :
      (𝔼 H, ‖P.returnOp κ p (H p.left) H (g H)‖^2) =
        (𝔼 H, 𝔼 a, ‖L H a p (g (G H a p.left))‖^2) := by
    simpa only [L, G, update_self] using (Collision.resample p.left
      (fun H => ‖P.returnOp κ p (H p.left) H (g H)‖^2)).symm
  have h := expect_le_expect (s := univ) fun H _ => expect_le_expect (s := univ) fun a _ => point H a
  simp only [← mul_expect, expect_add_distrib, expect_sum_comm] at h
  simp only [returnEffect1_quad, returnEffect0_quad, expect_sum_comm, reindex, L, G] at h ⊢
  exact h

end
end Collision.Circuit
