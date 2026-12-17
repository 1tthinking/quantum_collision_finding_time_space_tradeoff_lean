module

public import Collision.CubeRootChanges
import Mathlib.Tactic

/-! # Averaging the two changes of state

The weights include the choice of a uniform common label. Compared with
`Kewen/right.tex`, the record matrices `Y` and right multipliers `R` absorb a
factor `√N`. Thus averaging their squared norms over that label implements
the original sum, while the partner estimates use a fresh uniform label.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
noncomputable section

/-- A fixed mask, visible table, common label and choice of auxiliary randomness.
The finite dimensions may vary with this choice. -/
structure ChangeSample (ε T H : ℝ) where
  hidden : ℕ
  visible : ℕ
  rows : ℕ
  cols : ℕ
  out : ℕ
  X : Matrix (Fin rows) (Fin cols) ℂ
  X' : Matrix (Fin rows) (Fin cols) ℂ
  Y : Fin hidden → Matrix (Fin rows) (Fin out) ℂ
  R : Fin hidden → Matrix (Fin cols) (Fin out) ℂ
  W : Fin visible → Matrix (Fin rows) (Fin cols) ℂ
  Z : Fin visible → Matrix (Fin rows) (Fin rows) ℂ
  P : Fin hidden → Matrix (Fin rows) (Fin out) ℂ →ₗ[ℂ] Matrix (Fin rows) (Fin out) ℂ
  Q : Fin hidden → Matrix (Fin rows) (Fin out) ℂ → Matrix (Fin rows) (Fin out) ℂ
  Q' : Fin hidden → Matrix (Fin rows) (Fin cols) ℂ → Matrix (Fin rows) (Fin cols) ℂ
  joint : RightCap R (H * ε⁻¹^2 * (ε^3 * T))
  single : SingleCap R (H * ε⁻¹^2)
  partner : LeftCap Z (H * T)
  contraction : ∀ i A, hs (P i A) ≤ hs A
  preserve : ∀ i k A, P i (Z k * A) = Z k * P i A
  disjoint : ∀ A, ∑ i, hs (Q' i A) ≤ hs A
  commute : ∀ i A, Q i (A * R i) = Q' i A * R i

namespace ChangeSample
variable {ε T H : ℝ} (s : ChangeSample ε T H)

/- The two errors of (earlyeq), followed by the three of (lateeq). -/
def recordError : ℝ := ∑ i, hs (s.Y i - s.X * s.R i)
def tagError : ℝ := ∑ i, hs (s.P i (s.X * s.R i))
def inputChange : ℝ := hs (s.X - s.X')
def partnerMass : ℝ := ∑ k, hs (s.W k)
def partnerError : ℝ := ∑ k, hs (s.W k - s.Z k * s.X)

/- The four costs after combining the changes. -/
def input : ℝ := ∑ i, hs (s.Y i - s.X' * s.R i)
def endpoints : ℝ := ∑ k, ∑ i, hs (s.W k * s.R i)
def own : ℝ := ∑ k, ∑ i, hs (s.Q i (s.W k * s.R i))
def other : ℝ := ∑ k, ∑ i, hs (s.P i (s.W k * s.R i))

theorem bounds (hH : 0 ≤ H) :
    s.input ≤ 2 * s.recordError + 2 * (H*ε⁻¹^2*(ε^3*T)) * s.inputChange ∧
    s.endpoints ≤ H*ε⁻¹^2*(ε^3*T) * s.partnerMass ∧
    s.own ≤ H*ε⁻¹^2 * s.partnerMass ∧
    s.other ≤ 2 * (H*ε⁻¹^2*(ε^3*T)) * s.partnerError + 2 * (H*T) * s.tagError :=
  change_bounds s.X s.X' s.Y s.W s.P s.Q s.Q' s.joint s.partner s.single
    (mul_nonneg hH (sq_nonneg _)) s.contraction s.preserve s.disjoint s.commute

end ChangeSample

/-- A finite family of matrix comparisons. -/
structure ChangeFamily (ε T H : ℝ) where
  size : ℕ
  weight : Fin size → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  sample : Fin size → ChangeSample ε T H

namespace ChangeFamily
variable {ε T H : ℝ} (M : ChangeFamily ε T H)

def input : ℝ := ∑ a, M.weight a * (M.sample a).input
def endpoints : ℝ := ∑ a, M.weight a * (M.sample a).endpoints
def own : ℝ := ∑ a, M.weight a * (M.sample a).own
def other : ℝ := ∑ a, M.weight a * (M.sample a).other

end ChangeFamily

/-- The five mean estimates of (earlyeq) and (lateeq). -/
structure Changes (ε T H : ℝ) extends ChangeFamily ε T H where
  record_le : ∑ a, weight a * (sample a).recordError ≤ H * ε * (ε^3 * T)
  tag_le : ∑ a, weight a * (sample a).tagError ≤ H * ε^3 / ε
  input_le : ∑ a, weight a * (sample a).inputChange ≤ H * ε^6
  mass_le : ∑ a, weight a * (sample a).partnerMass ≤ H * ε^6 * T
  partner_le : ∑ a, weight a * (sample a).partnerError ≤ H

namespace Changes
variable {ε T H : ℝ} (M : Changes ε T H)

private theorem weighted_one {f g : Fin M.size → ℝ} {u b : ℝ} (hu : 0 ≤ u)
    (hg : ∑ a, M.weight a * g a ≤ b) (hf : ∀ a, f a ≤ u * g a) :
    ∑ a, M.weight a * f a ≤ u * b := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hg hu)
  rw [mul_sum]
  exact sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (hf a) (M.nonneg a)).trans_eq
    (mul_left_comm _ _ _)

private theorem weighted_two {f g h : Fin M.size → ℝ} {u v b c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : ∑ a, M.weight a * g a ≤ b) (hh : ∑ a, M.weight a * h a ≤ c)
    (hf : ∀ a, f a ≤ u * g a + v * h a) :
    ∑ a, M.weight a * f a ≤ u * b + v * c := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hg hu)
    (mul_le_mul_of_nonneg_left hh hv))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (hf a) (M.nonneg a)).trans_eq ?_
  ring

/-- Averaged errors in the input replacement, endpoints, retained address
and other hidden addresses, before the time and mask factors. -/
theorem bounds (he : 0 < ε) (hT : 0 ≤ T) (hH : 1 ≤ H) :
    M.input ≤ 2 * (H*ε*(ε^3*T) + H*ε⁻¹^2*(ε^3*T) * (H*ε^6)) ∧
    M.endpoints ≤ H*ε⁻¹^2*(ε^3*T) * (H*ε^6*T) ∧
    M.own ≤ H*ε⁻¹^2 * (H*ε^6*T) ∧
    M.other ≤ 2 * (H*ε⁻¹^2*(ε^3*T)*H + H*T*(H*ε^3/ε)) := by
  have hH0 := zero_le_one.trans hH
  have step (a : Fin M.size) := (M.sample a).bounds hH0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_add, ← mul_assoc 2 (H*ε⁻¹^2*(ε^3*T))]
    exact M.weighted_two (by positivity) (by positivity) M.record_le M.input_le
      (fun a => (step a).1)
  · exact M.weighted_one (by positivity) M.mass_le (fun a => (step a).2.1)
  · exact M.weighted_one (by positivity) M.mass_le (fun a => (step a).2.2.1)
  · rw [mul_add, ← mul_assoc 2 (H*ε⁻¹^2*(ε^3*T)), ← mul_assoc 2 (H*T)]
    exact M.weighted_two (by positivity) (by positivity) M.partner_le M.tag_le
      (fun a => (step a).2.2.2)

end Changes
end
end Collision.CubeRoot
