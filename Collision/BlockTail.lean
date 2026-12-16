module

public import Collision.Anova
public import Collision.BlockOperator

/-! Operator-norm lifting for concrete block effects by indicator degree, with
the uniform-table normalization carried through the Hilbert-space quadratic form. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

/-- A single pure input branch has its original Hilbert norm. -/
theorem seed_mass (κ : B) (v : Register Q) : ∑ k, mass (seed κ v k) = ‖v‖ ^ 2 := by
  classical
  rw [sum_eq_single κ]
  · simp [seed, mass, PiLp.norm_sq_eq_of_L2]
  · intro k _ h
    simp [seed, Pi.single_eq_of_ne h, mass]
  · simp

omit [Nonempty Y] in
theorem seed_energy (κ : B) (g : (X → Y) → Register Q) :
    inputEnergy (fun H => seed κ (g H)) = Degree.energy g := by
  simp [inputEnergy, Degree.energy, seed_mass]

omit [Nonempty Y] in
theorem seed_influence (κ : B) (g : (X → Y) → Register Q) :
    influence (fun H => seed κ (g H)) = ∑ i, 𝔼 H, 𝔼 z, ‖g (update H i z) - g H‖ ^ 2 := by
  simp only [influence, ← Pi.sub_apply, ← map_sub, seed_mass]

/-- A low-degree quadratic-form bound for an actual oracle-dependent positive
effect gives an operator-norm exceptional set of size at most `dim Q / 2^(2m)`. -/
theorem effect_tail {d₀ m : ℕ} (hm : 0 < m) (K : (X → Y) → Register Q →L[ℂ] Register Q)
    (hK : ∀ H, (K H).IsPositive) (hd : K ∈ Degree.atMost X Y _ d₀) {a : ℝ} (ha : 0 ≤ a)
    (hq : ∀ g ∈ Degree.atMost X Y (Register Q) (m*d₀),
      (𝔼 H, (inner ℂ (K H (g H)) (g H)).re) ≤ a * Degree.energy g) :
    (𝔼 H, if 2*a < ‖K H‖ then (1:ℝ) else 0) ≤ Fintype.card Q / (2:ℝ)^(2*m) := by
  classical
  let β := EuclideanSpace.basisFun Q ℂ
  apply TraceMoment.trace_tail K hK β hm ha
  apply TraceMoment.trace_moment K hK β (Degree.hilbert X Y (Register Q)) Degree.hilbert_mono
    (fun j => Degree.constant (β j)) d₀ (fun d x hx => Degree.apply_mem hd hx) m ha
  intro g hg
  have h := hq g.ofLp hg
  have hc : (0:ℝ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
  rw [Degree.energy, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hc] at h
  change (∑ H, inner ℂ (K H (g H)) (g H)).re ≤ _
  rw [Complex.re_sum, PiLp.norm_sq_eq_of_L2]
  exact h

/-- The exceptional-set estimate for the two-change block effect of Proposition 4.4. -/
theorem testEffect_tail {b m : ℕ} (P : Circuit X Y Q B b) (κ : B) (hm : 0 < m) :
    (𝔼 H, if 2 * (128 * (b:ℝ)^2 * (b + 4*m*b)) < ‖P.testEffect κ H‖
      then (1:ℝ) else 0) ≤ Fintype.card Q / (2:ℝ)^(2*m) := by
  apply effect_tail hm _ (P.testEffect_positive κ) (P.testEffect_degree κ) (by positivity)
  intro g hg
  rw [P.test_quadratic κ g]
  have h := P.frozenMoment_le (fun H => seed κ (g H))
  rw [seed_energy, seed_influence] at h
  have hi := Degree.influence_of_degree hg
  push_cast at hi
  apply h.trans
  nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 128*(b:ℝ)^2)]

end
end Collision.Circuit
