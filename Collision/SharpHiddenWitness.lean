module

public import Collision.SharpHiddenProbe
public import Collision.SharpHiddenRound
public import Collision.SharpAttain
import Mathlib.Tactic

/-! # Scalar growth witness for an arbitrary adaptive block

First sum over the columns of the completed segment to handle a
unit input which may depend on the oracle. Then sum over the sixteen
possible means of the weight chosen from the attaining label vector. -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset Circuit
open scoped BigOperators ComplexConjugate
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype Q] [Fintype B]
  {ρ m : ℝ} {b : ℕ}

theorem transformed_growth (w : (X → Y) → Y → ℝ) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = m) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1)
    (D : Circuit X Y Q B b) (v : (X → Y) → Register Q) (hv : ∀ G, ‖v G‖ = 1) (z : ℂ) :
    (𝔼 G, ‖transformed D (v G).ofLp (w G) z G‖^2) ≤
      (Fintype.card Q:ℝ)/(1-ρ^2)*Real.exp (2*(b:ℝ)/ρ*‖z‖) := by
  classical
  let A := (1-ρ^2)⁻¹ * Real.exp (2*(b:ℝ)/ρ*‖z‖)
  calc
    _ ≤ 𝔼 G, ∑ j, ‖transformed D (Pi.single j 1) (w G) z G‖^2 :=
      expect_le_expect fun G _ => transformed_bound D (v G) (hv G) (w G) z G
    _ ≤ ∑ _ : Q, A := by
      rw [expect_sum_comm]
      refine sum_le_sum fun j _ => ?_
      have h := adaptiveSegment w hm hml hr hrl hw hw₂ D.dilated (live (Pi.single j 1)) z
      have hs : mass (Pi.single j (1:ℂ)) = 1 := by
        unfold mass
        rw [sum_eq_single j]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      rw [live_mass, hs, mul_one] at h
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, transformed_apply]
      exact h
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold A
      ring

theorem probe_growth (w : (X → Y) → Y → ℝ) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = m) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1)
    (D : Circuit X Y Q B b) (v : (X → Y) → Register Q) (hv : ∀ G, ‖v G‖ = 1) (z : ℂ) :
    (𝔼 G, ‖refresh (w G) z (fun H => (probe D (v G).ofLp G H : ℂ)) G‖^2) ≤
      (Fintype.card Q:ℝ)/(1-ρ^2)*Real.exp (2*(b:ℝ)/ρ*‖z‖) := by
  apply (expect_le_expect fun G _ => probe_bound D (v G) (hv G) (w G) z G).trans
  rw [← expect_div, expect_add_distrib]
  have h := transformed_growth w hm hml hr hrl hw hw₂ D v hv z
  have hc := transformed_growth w hm hml hr hrl hw hw₂ D v hv (conj z)
  rw [Complex.norm_conj] at hc
  linarith

theorem binned_growth (w : (X → Y) → Y → ℝ) (j : (X → Y) → Fin 16)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = binMean (j i)) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1)
    (D : Circuit X Y Q B b) (v : (X → Y) → Register Q) (hv : ∀ G, ‖v G‖ = 1) (z : ℂ) :
    (𝔼 G, ‖refresh (w G) z (fun H => (probe D (v G).ofLp G H : ℂ)) G‖^2) ≤
      (Fintype.card Q:ℝ)*16/(1-ρ^2)*Real.exp (2*(b:ℝ)/ρ*‖z‖) := by
  let W (k : Fin 16) (G : X → Y) := if j G = k then w G else fun _ : Y => binMean k
  have hW (k : Fin 16) (G : X → Y) : (𝔼 y, W k G y) = binMean k := by
    by_cases h : j G = k <;> simp [W, h, hw]
  have hW₂ (k : Fin 16) (G : X → Y) : (𝔼 y, W k G y ^ 2) ≤ 1 := by
    by_cases h : j G = k
    · simpa only [W, ite_eq_left h] using hw₂ G
    · simp only [W, ite_eq_right h, Fintype.expect_const]
      nlinarith [binMean_pos k, binMean_le k]
  let F (k : Fin 16) (G : X → Y) :=
    ‖refresh (W k G) z (fun H => (probe D (v G).ofLp G H : ℂ)) G‖^2
  let A := (Fintype.card Q:ℝ)/(1-ρ^2)*Real.exp (2*(b:ℝ)/ρ*‖z‖)
  calc
    _ ≤ 𝔼 G, ∑ k, F k G := by
      refine expect_le_expect fun G _ => ?_
      have h : F (j G) G ≤ ∑ k, F k G :=
        single_le_sum (f := fun k => F k G) (fun k _ => sq_nonneg _) (mem_univ _)
      simpa only [F, W, ite_true] using h
    _ ≤ ∑ _ : Fin 16, A := by
      rw [expect_sum_comm]
      exact sum_le_sum fun k _ => probe_growth (W k) (binMean_pos k) (binMean_le k)
        hr hrl (hW k) (hW₂ k) D v hv z
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold A
      push_cast
      ring

end
end Collision.HiddenLift

namespace Collision.Circuit
open Finset HiddenLift
open scoped BigOperators
noncomputable section

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {d b : ℕ} [Nonempty (Fin d)]

/-- Every positive-length segment admits an entire scalar family controlling
its full second moment over the replacement label. -/
theorem scalarWitness (D : Circuit X Y (Fin d) B b) (κ : B) (hb : 0 < b)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) : D.ScalarGrowth κ ρ := by
  classical
  choose v hv ht using D.attainMoment κ
  let a (G : X → Y) (y : Y) := ‖D.labelMap κ G y (v G)‖^2
  let ε (G : X → Y) := Real.sqrt (𝔼 y, a G y ^ 2)
  choose j w hn hm hs hl using fun G => roundWeight (a G) (fun y => sq_nonneg _)
  have hp (G : X → Y) : 0 < 𝔼 y, w G y := by rw [hm G]; exact binMean_pos _
  let f (G : X → Y) (z : ℂ) :=
    refresh (w G) z (fun H => (probe D (v G).ofLp G H : ℂ)) G
  refine ⟨ε, f, fun _ => Real.sqrt_nonneg _, ht, fun G => refresh_differentiable _ _ _, ?_, ?_,
    ?_, ?_⟩
  · intro G
    simp only [f, refresh_zero, probe_self D (v G) (hv G), Complex.ofReal_one]
  · intro G
    rw [mul_assoc (4*(b:ℝ)^2)]
    exact (mul_le_mul_of_nonneg_left (hl G) (by positivity)).trans
      (probe_deriv D κ hb (v G) (hv G) G (w G) (hn G) (hp G))
  · intro G x hx
    exact refresh_neg (w G) (hn G) (hp G) (probe D (v G).ofLp G)
      (probe_le D (v G) (hv G) G) G x hx
  · intro z
    simpa only [Fintype.card_fin] using binned_growth w j hρ hρ1 hm hs D v hv z

end
end Collision.Circuit
