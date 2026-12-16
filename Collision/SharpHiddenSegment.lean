module

public import Collision.SharpHiddenConjugate
import Mathlib.Tactic

/-! # Adaptive refresh of an entire segment of oracle queries -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset Circuit
open scoped BigOperators
noncomputable section

variable {I X Y Q B : Type} [Fintype I] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype Q] [Fintype B]
  {ρ m : ℝ} {w : I → Y → ℝ} {b : ℕ}

private def act (K : Instrument Q Q B) (f : Q → Feature I) (a : B) (q : Q) : Feature I :=
  WithLp.toLp 2 fun i => K.map a (fun j => f j i) q

private theorem actBound (K : Instrument Q Q B) (f : Q → Feature I) :
    (∑ a, ∑ q, ‖act K f a q‖^2) ≤ ∑ q, ‖f q‖^2 := by
  simp only [act, PiLp.norm_sq_eq_of_L2]
  simp_rw [sum_comm (s := (univ : Finset Q)) (t := (univ : Finset I))]
  rw [sum_comm]
  exact sum_le_sum fun i _ => K.trace_le (fun j => f j i)

omit [Fintype Q] [Fintype B] in
private theorem commuteLinear {J : Type} [Fintype J] (c : J → ℂ)
    (f : J → Q → ℂ) (K : (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (q : Q) :
    (∑ i, c i * K (f i) q) = K (fun j => ∑ i, c i * f i j) q := by
  have he : (fun j => ∑ i, c i * f i j) = ∑ i, c i • f i := by
    funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

private theorem actRead (K : Instrument Q Q B) (f : Q → Feature I) (a : B) (q : Q)
    (k : Feature I) :
    inner ℂ k (act K f a q) = K.map a (fun j => inner ℂ k (f j)) q := by
  simp only [act, PiLp.inner_apply, RCLike.inner_apply]
  simp_rw [mul_comm _ (starRingEnd ℂ _)]
  exact commuteLinear _ (fun i j => f j i) _ _

namespace CellLift

/-- Lift every amplitude in one segment. This is a joint estimate on
all evaluation points, before selecting any of their individual values. -/
theorem segment (C : CellLift w ρ m) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1) (hw : ∀ i, 𝔼 y, w i y = m)
    (D : Circuit X Y Q B b) (v : Q → ℂ) (z : ℂ) :
    ∃ f : Outcomes B b → (X → Y) → Q → Feature I,
      (∀ e i G q, inner ℂ (C.k i) (f e G q) =
        refresh (w i) z (fun H => D.runSegment v H e q) G) ∧
      (∑ e, 𝔼 H, ∑ q, ‖f e H q‖^2) ≤ Real.exp (2*(b:ℝ)/ρ*‖z‖) * mass v := by
  have hp (i : I) : 0 < 𝔼 y, w i y := (hw i).symm ▸ hm
  induction D with
  | start =>
    refine ⟨fun _ _ q => v q • C.initial, ?_, ?_⟩
    · intro e i G q
      rw [inner_smul_right, C.initial_read, mul_one]
      exact (refreshConst (w i) (hp i) z _ G).symm
    · change (∑ _e : PUnit, 𝔼 _H : X → Y, ∑ q, ‖v q • C.initial‖^2) ≤ _
      simp only [Fintype.expect_const, Fintype.sum_unique, norm_smul, mul_pow, Nat.cast_zero,
        mul_zero, zero_div, zero_mul, Real.exp_zero, one_mul]
      refine sum_le_sum fun q _ => mul_le_of_le_one_right (sq_nonneg _) ?_
      exact pow_le_one₀ (norm_nonneg _) C.initial_le
  | @step n D O K ih =>
    obtain ⟨f,hread,hbound⟩ := ih
    let g (e : Outcomes B n) := C.gate O z (f e)
    let T (ea : Outcomes B n × B) (H : X → Y) := act K (g ea.1 H) ea.2
    refine ⟨T, ?_, ?_⟩
    · rintro ⟨e,a⟩ i G q
      change inner ℂ (C.k i) (act K (g e G) a q) =
        refresh (w i) z (fun H => K.map a (fun k => D.runSegment v H e ((O.perm H).symm k)) q) G
      have he (k : Q) := C.gate_read hp O z (f e) (fun H => D.runSegment v H e)
        (hread e) i G k
      rw [actRead]
      simp only [g, he, refresh]
      exact (commuteLinear _ (fun H k => D.runSegment v H e ((O.perm H).symm k)) _ _).symm
    · change (∑ ea : Outcomes B n × B, 𝔼 H, ∑ q, ‖T ea H q‖^2) ≤ _
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ e, Real.exp (2*‖z‖/ρ) * (𝔼 H, ∑ q, ‖f e H q‖^2) := by
          refine sum_le_sum fun e _ => ?_
          rw [← expect_sum_comm]
          apply le_trans _ (C.gate_bound hm hml hr hrl O z (f e))
          exact expect_le_expect fun H _ => actBound K (g e H)
        _ = Real.exp (2*‖z‖/ρ) * (∑ e, 𝔼 H, ∑ q, ‖f e H q‖^2) := (Finset.mul_sum ..).symm
        _ ≤ Real.exp (2*‖z‖/ρ) * (Real.exp (2*(n:ℝ)/ρ*‖z‖) * mass v) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          push_cast
          congr 2
          ring

end CellLift

/-- The input is fixed, but the weight function may be chosen after
observing the entire ordinary oracle. -/
theorem adaptiveSegment (w : (X → Y) → Y → ℝ) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1)
    (hw : ∀ i, 𝔼 y, w i y = m) (hw₂ : ∀ i, 𝔼 y, w i y ^ 2 ≤ 1)
    (D : Circuit X Y Q B b) (v : Q → ℂ) (z : ℂ) :
    (𝔼 G, ∑ e, ∑ q, ‖refresh (w G) z (fun H => D.runSegment v H e q) G‖^2) ≤
      (1-ρ^2)⁻¹ * (Real.exp (2*(b:ℝ)/ρ*‖z‖) * mass v) := by
  obtain ⟨C⟩ := cellLiftExists w hm hml hr hrl hw hw₂
  obtain ⟨f,he,hf⟩ := C.segment hm hml hr hrl hw D v z
  have hp : 0 < 1-ρ^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hp.le))
  rw [expect_sum_comm, Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_expect]
  refine expect_le_expect fun G _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (C.k_bound G) (sq_nonneg _))

end
end Collision.HiddenLift
