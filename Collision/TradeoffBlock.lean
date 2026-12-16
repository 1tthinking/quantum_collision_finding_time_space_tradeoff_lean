module
public import Collision.SharpTilt
public import Collision.DiagonalBlockFresh
public import Collision.SignedLiftBound
import Mathlib.Tactic

/-! Combining the hidden, revisit, and fresh estimates on one long prefix. -/

@[expose] public section
namespace Collision.Tradeoff
open Real Finset SignedLift Circuit
open scoped BigOperators
noncomputable section

variable {M N S d m b t : ℕ} [NeZero N] [Nonempty (Fin d)]

theorem long_step (κ : Fin m) (hd : d ≤ 2^S)
    (L : Circuit (Fin M) (Fin N) (Fin d) (Fin m) t)
    (D : Circuit (Fin M) (Fin N) (Fin d) (Fin m) b)
    (init : Fin m → Fin d → ℂ) (hi : ∑ k, mass (init k) ≤ 1)
    (hl : Large N S (t+b)) (hw : Window t b)
    (inh : √2 + L.diagonal init ≤ budget S t)
    (growth : ∀ P : Circuit (Fin M) (Fin N) (Fin d) (Fin m) b, P.ScalarGrowth κ 0.985)
    (fresh : ∀ r < b, (𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) ≤ 0.9 * r * (S:ℝ))
    (lo : ∀ g, form D.diagA0 g ≤ 8 * q g + 4 * b * Degree.energy g)
    (up : ∀ g, form D.diagA1 g ≤ 9/4 * form D.diagA0 g + 36/5 * q g) :
    √2 + (L.append D).diagonal init ≤ budget S (t+b) := by
  have hb : 0 < b := by have := hw.length; omega
  have h₀ := D.diagA0_budget κ hb hl.space fresh
  have hfin : Module.finrank ℂ (Register (Fin d)) ≤ 2^S := by
    simpa [Register] using hd
  have h₁ := SignedLift.norm_bound hl.space hb hfin D.diagA0 D.diagA1
    D.diagA0_positive D.diagA1_positive D.diagA0_degree D.diagA1_degree lo up h₀
  have ha := (L.diagA_le D init hi hb).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  exact block_budget hl.space hw.positive hw.upper (fun r => L.diagLoad (D.atCut r).2 init)
    (L.diagX_budget D κ init hi hl hw hd growth) ha
    (fun r hr => (L.diagLoad_le (D.atCut r).2 κ init hi).trans (fresh r hr))
    (L.diagonal_append D κ init hi) inh

omit [NeZero N] in
theorem no_branches {T : ℕ} (A : Algorithm (Fin M) (Fin N) (AddressPair (Fin M)) T S)
    (hempty : IsEmpty (Fin A.branches)) :
    (N:ℝ)*collisionSuccess A ≤ 128*(S:ℝ)*(T:ℝ)^(5/2:ℝ) := by
  have h : collisionSuccess A = 0 := by
    have h0 (H) (p) : A.reportProb H p = 0 := by simp [Algorithm.reportProb, Algorithm.Env]
    simp [collisionSuccess,success,h0]
  rw [h, mul_zero]; positivity

end
end Collision.Tradeoff

