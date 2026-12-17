module

public import Collision.CubeRootBadMass
import all Collision.CubeRootBadMass
import Mathlib.Tactic

/-! # Clipping a mixture of prefix distributions

Form the proposal once, from the conditional law of the whole mixture.
The list bound applies to every prefix with this same proposal. Only
linear estimates pass through the mixture. The conditional tail bound
is applied after mixing.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B I K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] [Fintype I] [Fintype K] {T : ℕ} {m ε ρ θ : ℝ}
  {init : B → Q → ℂ} {w : Draw X Y → ℝ}

/-- The linear test property of a subconvex combination of prefix draws. -/
def SubconvexDraw (init : B → Q → ℂ) (T : ℕ) (ρ θ : ℝ) (w : Draw X Y → ℝ) : Prop :=
  ∀ (f : Draw X Y → ℝ) {C : ℝ}, 0 ≤ C →
    (∀ t, t ≤ T+1 → ∀ P : Circuit X Y Q B t, ∑ z, drawWeight P init ρ θ z * f z ≤ C) →
    ∑ z, w z * f z ≤ C

omit [DecidableEq Y] in
theorem subconvexDraw_of_sum {J : Type} [Fintype J] {t : J → ℕ}
    (P : ∀ j, Circuit X Y Q B (t j)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j ≤ 1)
    (ht : ∀ j, t j ≤ T+1) (hw : ∀ z, w z = ∑ j, p j * drawWeight (P j) init ρ θ z) :
    SubconvexDraw init T ρ θ w := by
  intro f C hC hf
  simp only [hw, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  apply (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf _ (ht j) (P j)) (hp j)).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hC hs

theorem SubconvexDraw.nonneg (hw : SubconvexDraw init T ρ θ w)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (z : Draw X Y) :
    0 ≤ w z := by
  have h := hw (fun z' => if z = z' then -1 else 0) (C := 0) le_rfl
    (fun _ _ P => by simpa [mul_ite] using drawWeight_nonneg P init hρ hρ' hθ hθ' z)
  simpa [mul_ite] using h

variable [Nonempty Y]

theorem SubconvexDraw.support (hw : SubconvexDraw init T ρ θ w)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (z : Draw X Y)
    (hz : w z ≠ 0) : nHidden z ≤ (T:ℝ)+1 := by
  by_contra! h
  have h0 (t : ℕ) (ht : t ≤ T+1) (P : Circuit X Y Q B t) : drawWeight P init ρ θ z = 0 := by
    by_contra he
    exact h.not_ge ((hidden_support P init ρ θ z he).trans (by exact_mod_cast ht))
  have h1 := hw (fun z' => if z = z' then 1 else 0) (C := 0) le_rfl
    (fun t ht P => by simp [mul_ite, h0 t ht P])
  exact hz (le_antisymm (by simpa [mul_ite] using h1) (hw.nonneg hρ hρ' hθ hθ' z))

omit [DecidableEq Y] [Nonempty Y] in
private theorem mul_test (hw : SubconvexDraw init T ρ θ w) (f : Draw X Y → ℝ)
    (hf : ∀ t, t ≤ T+1 → ∀ P : Circuit X Y Q B t,
      ((T:ℝ)+1) * (∑ z, drawWeight P init ρ θ z * f z) ≤ 8) :
    ((T:ℝ)+1) * (∑ z, w z * f z) ≤ 8 := by
  have h := hw (fun z => ((T:ℝ)+1) * f z) (C := 8) (by norm_num) (fun t ht P => by
    simpa only [mul_sum, mul_left_comm ((T:ℝ)+1)] using hf t ht P)
  simpa only [mul_sum, mul_left_comm ((T:ℝ)+1)] using h

theorem badLabels_subconvex (hw : SubconvexDraw init T ρ θ w)
    (hcard : Fintype.card X = Fintype.card Y) (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε) :
    (∑ z, w z * ∑ i, ∑ y ∈ badLabels (ε⁻¹^2) m (nonblank w (observe z)) i,
      outcome z i (some y)) ≤ 1024 * log (2 * Fintype.card Y) * (ε*m) := by
  have hρ1 : ρ ≤ 1 := hρ'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have hθ1 : θ ≤ 1 := by linarith
  have hm' : 0 < m := by
    have hT : 0 < (T:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le hscale) (by positivity)
    rw [hm]; positivity
  have hw' := hw.nonneg hρ hρ1 hθ hθ1
  have ht (t : ℕ) (ht : t ≤ T+1) (P : Circuit X Y Q B t) :=
    prefix_tails P init hi ht he he' hscale hm hρ hρ' hθ hθ'
  have hd := mul_test hw (fun z => if 8*m ≤ nHidden z then 1 else 0)
    (fun t h P => (ht t h P).1)
  have ha := mul_test hw (fun z => if 8*(ε*m) ≤ nSample z then 1 else 0)
    (fun t h P => (ht t h P).2)
  have hex := exceptional_mass w nHidden nSample observe hw' hm'.le
    (by intro z; unfold nHidden; positivity) (hw.support hρ hρ1 hθ hθ1) hd ha
  have hh : ∑ z, w z * hitCost w (ε⁻¹^2) m ε z ≤
      ⌊8*(ε*m)⌋₊ * log (Fintype.card X * (Fintype.card Y : ℝ) + 1) +
      ((T+1 : ℕ) : ℝ) * (16 * √((exp 1 - 1) * (17 / ε⁻¹^2)) * ρ) := by
    apply hw
    · have hl : 0 ≤ log (Fintype.card X * (Fintype.card Y : ℝ) + 1) :=
        log_nonneg (le_add_of_nonneg_left (by positivity))
      positivity
    intro t ht P
    apply (hitCost_bound w hw' P init hi (by positivity : 0 < ε⁻¹^2) hm'
      hρ hρ1 hθ hθ1 ε).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  apply le_trans _ (le_trans (add_le_add hh hex) ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (charge _ _ _ _ _) (hw' z)
  rw [hcard]
  exact scaled_charge (Nat.succ_le_of_lt Fintype.card_pos) le_rfl he he' hscale hm hρ hρ'

theorem recordBadMass_subconvex (hw : SubconvexDraw init T ρ θ w)
    (hcard : Fintype.card X = Fintype.card Y) (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε)
    (Ymat : Data X Y → X → Option Y → Matrix I K ℂ)
    (hY : ∀ g i y, hs (Ymat g i (some y)) =
      ∑ z with observe z = g, w z * outcome z i (some y)) :
    ∑ g, recordBadMass (Ymat g) (probability w g) (ε⁻¹^2) m ≤
      1024 * log (2 * Fintype.card Y) * (ε*m) := by
  rw [badMass_eq w Ymat hY]
  exact badLabels_subconvex hw hcard hi he he' hscale hm hρ hρ' hθ hθ'

end
end Collision.CubeRoot.Records
