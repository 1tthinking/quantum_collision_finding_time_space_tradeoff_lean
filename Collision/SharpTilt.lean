module
public import Collision.SharpHiddenGrowth
public import Collision.SharpNumbers
public import Collision.ScalarDerivative
import Mathlib.Tactic

@[expose] public section
namespace Collision.Tradeoff
open Finset
open scoped BigOperators

noncomputable section

theorem tilt {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (q ε : I → Ω → ℝ) (f : I → Ω → ℂ → ℂ)
    (hq : ∀ i H, 0 ≤ q i H) (hq1 : ∀ i H, q i H ≤ 1)
    {δ b S d : ℝ} (hδ : 0 < δ) (hb : 0 < b) (hs : 164 ≤ S)
    (hc : d / δ ≤ Real.exp (2*(0.407*S-1)))
    (hm : (∑ i, w i * (𝔼 H, q i H)) ≤ δ)
    (he : ∀ i H, 0 ≤ ε i H)
    (hf : ∀ i H, Differentiable ℂ (f i H)) (hf0 : ∀ i H, f i H 0 = 1)
    (hr : ∀ i H, 4*b^2*0.995*ε i H ≤ 2*(deriv (f i H) 0).re)
    (hneg : ∀ i H (x : ℝ), x ≤ 0 → (f i H x).im = 0 ∧ ‖f i H x‖ ≤ 1)
    (growth : ∀ i (z : ℂ), (𝔼 H, ‖f i H z‖^2) ≤ d*Real.exp (2*b/0.985*‖z‖)) :
    (∑ i, w i * (𝔼 H, q i H * ε i H)) ≤ δ*(0.53*S/b) := by
  let μ (p : I × Ω) := w p.1 * q p.1 p.2 / Fintype.card Ω / δ
  have hμ : ∀ p, 0 ≤ μ p := fun p => by unfold μ; have := hw p.1; have := hq p.1 p.2; positivity
  have heq (a : I → Ω → ℝ) :
      (∑ p, μ p * a p.1 p.2) = (∑ i, w i * (𝔼 H, q i H * a i H)) / δ := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.expect_eq_sum_div_card, mul_sum, sum_div, ← mul_div_assoc]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun H _ => by unfold μ; ring
  have hp : ∑ p, μ p ≤ 1 := by
    have h := heq (fun _ _ => 1)
    simp only [mul_one] at h
    rw [h, div_le_iff₀ hδ, one_mul]; exact hm
  have hg (z : ℂ) : (∑ p, μ p * ‖f p.1 p.2 z‖^2) ≤
      Real.exp (2 * (0.407*S-1+b/0.985*‖z‖)) := by
    rw [heq (fun i H => ‖f i H z‖^2)]
    have hi (i : I) : (𝔼 H, q i H * ‖f i H z‖^2) ≤ d*Real.exp (2*b/0.985*‖z‖) :=
      le_trans (expect_le_expect fun H _ => mul_le_of_le_one_left (sq_nonneg _) (hq1 i H)) (growth i z)
    apply le_trans (div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)) hδ.le)
    rw [← sum_mul, hw1, one_mul, mul_div_right_comm, mul_add,
      show 2*(b/0.985*‖z‖) = 2*b/0.985*‖z‖ by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hder := weighted_derivative μ (fun p => 4*b^2*0.995*ε p.1 p.2)
    (fun p => f p.1 p.2) hμ hp (fun p => by have := he p.1 p.2; positivity)
    (fun p => hf _ _) (fun p => hf0 _ _) (fun p => hr _ _) (fun p => hneg _ _)
    (show 2 ≤ 0.407*S by linarith) (by positivity : 0 < b/0.985) hg
  have hfin := hder.trans (slope_growth S b (by linarith) hb)
  simp only [mul_left_comm (μ _), ← mul_sum] at hfin
  rw [heq ε] at hfin
  exact (div_le_iff₀' hδ).mp ((mul_le_mul_iff_right₀ (by positivity : 0 < 4*b^2*0.995)).mp hfin)

end
end Collision.Tradeoff

namespace Collision.Circuit
open Finset Tradeoff PhaseMask HiddenDatabase
open scoped BigOperators Classical
noncomputable section

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {d b t N S : ℕ} [Nonempty (Fin d)]

theorem diagX_budget (L : Circuit X Y (Fin d) B t) (D : Circuit X Y (Fin d) B b)
    (κ : B) (init : B → Fin d → ℂ) (hi : ∑ k, mass (init k) ≤ 1)
    (hl : Large N S (t+b)) (hw : Window t b) (hd : d ≤ 2^S)
    (grow : ∀ P : Circuit X Y (Fin d) B b, P.ScalarGrowth κ 0.985) :
    L.diagX D κ init ≤ 4*(b:ℝ)^2 * (12.9 * S * Real.sqrt (t:ℝ)) := by
  let δ := 0.077/(b:ℝ)
  let c := (1-δ)/(1+δ)
  have hb : 0 < b := by have := hw.length; omega
  have hd0 := Fin.pos_iff_nonempty.mpr ‹Nonempty (Fin d)›
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := (div_lt_iff₀ (by positivity : 0 < (b:ℝ))).mpr (by
    have : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hb)
    linarith)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have hc1 : c < 1 := (div_lt_iff₀ (by positivity : 0 < 1+δ)).mpr (by linarith)
  have hsc : δ*(1+c) ≤ 1-c := by unfold c; field_simp; linarith
  refine le_trans (L.sharpDiagX D κ init hi hb hδ hc hc1 hsc (by norm_num : (0:ℝ)<0.77)
    (u := 0.53*S/b) ?_) (diagX_numeric hw hd0 hd)
  apply LabelMomentBound.of_raw hδ.le
  intro law hc' hc1'
  unfold ScalarGrowth at grow
  choose ε f he ht hf hf0 hr hneg hg using fun ω : law.Table X =>
    grow (D.filtered (law.sector ω) (law.contract hc' hc1' ω))
  refine ⟨ε,he,ht,?_⟩
  intro q hq hq1 hm
  exact tilt law.weightTable (law.nonneg_table hδ.le) law.sum_table q ε f hq hq1 hδ
    (by positivity) (by exact_mod_cast hl.space) (log_growth hl hw hd0 hd) hm he hf hf0 hr hneg hg

end
end Collision.Circuit

