module

public import Collision.CubeRootEntropy
public import Collision.CubeRootSampling
import Mathlib.Tactic

/-! # Information about a visible partner

The first estimate in (budget) of `Kewen/right.tex`. The information about a
coin selecting between two independent labels is bounded by the gain from
revealing the label. Summing over visible coordinates at a suitable mask
density costs the entropy bound divided by the density.
-/

@[expose] public section
namespace Collision.CubeRoot
open Function Finset Real Sampling
open scoped BigOperators ComplexOrder NNRat
noncomputable section

variable {Y R : Type} [Fintype Y] [Nonempty Y] [Fintype R] [DecidableEq R]

/-- The information χ/2 in a fair coin choosing between two work states. -/
def coinInfo (P Q : Matrix R R ℂ) : ℝ :=
  entropy (𝔼 b : Bool, if b then P else Q) -
    (𝔼 b : Bool, entropy (if b then P else Q))

theorem coinInfo_nonneg {P Q : Matrix R R ℂ} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    0 ≤ coinInfo P Q := by
  apply sub_nonneg.mpr
  exact entropy_concave (fun b : Bool => if b then P else Q) (by
    intro b
    cases b <;> simp [hp,hq])

theorem coin_mean {E : Type} [AddCommMonoid E] [Module ℚ≥0 E] (f : Y → E) :
    (𝔼 i, 𝔼 j, 𝔼 b : Bool, if b then f i else f j) = 𝔼 i, f i := by
  conv_lhs =>
    enter [2,i]
    rw [expect_comm]
  rw [expect_comm]
  refine (expect_congr rfl (g := fun _ : Bool => 𝔼 i, f i) ?_).trans (Fintype.expect_const _)
  intro b _
  cases b <;> simp

theorem coinInfo_le (P : Y → Matrix R R ℂ) (hp : ∀ y, (P y).PosSemidef) :
    (𝔼 i, 𝔼 j, coinInfo (P i) (P j)) ≤ entropy (𝔼 i, P i) - 𝔼 i, entropy (P i) := by
  let M (i j : Y) := 𝔼 b : Bool, if b then P i else P j
  have hm (i j) : (M i j).PosSemidef := by
    apply pos_expect
    intro b
    cases b <;> simp [hp]
  have hn : (𝔼 i, 𝔼 j, entropy (M i j)) ≤ entropy (𝔼 i, P i) := by
    apply (expect_le_expect (s := univ) fun i _ => entropy_concave (M i) (hm i)).trans
    rw [← coin_mean P]
    exact entropy_concave (fun i => 𝔼 j, M i j) (fun i => pos_expect _ (hm i))
  simp only [coinInfo, expect_sub_distrib, apply_ite entropy]
  rw [coin_mean (fun i => entropy (P i))]
  exact sub_le_sub hn le_rfl

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Average work entropy when the entries selected by m are hidden. -/
def hiddenEntropy (M : (X → Y) → Matrix R R ℂ) (m : X → Bool) : ℝ :=
  𝔼 H, entropy (mixed M m H)

/-- Compare the original table and the table with one freshly chosen entry. -/
def partnerInfo (M : (X → Y) → Matrix R R ℂ) (m : X → Bool) (i : X) : ℝ :=
  𝔼 H, 𝔼 z, coinInfo (mixed M m H) (mixed M m (update H i z))

theorem partnerInfo_gain (M : (X → Y) → Matrix R R ℂ)
    (hp : ∀ H, (M H).PosSemidef) (m : X → Bool) (i : X) (hi : m i = false) :
    partnerInfo M m i ≤ increment (hiddenEntropy M) i m := by
  have hu : update m i false = m := hi ▸ update_eq_self i m
  have h (H : X → Y) :
      (𝔼 a, 𝔼 z, coinInfo (mixed M m (update H i a)) (mixed M m (update H i z))) ≤
        entropy (mixed M (update m i true) H) -
          𝔼 a, entropy (mixed M m (update H i a)) := by
    rw [mixed_step, hu]
    exact coinInfo_le (fun a => mixed M m (update H i a)) (fun _ => mixed_pos hp _ _)
  have h' := expect_le_expect (s := univ) fun H _ => h H
  rw [expect_sub_distrib, resample i (fun H => entropy (mixed M m H))] at h'
  rw [increment, hu, hiddenEntropy, hiddenEntropy]
  unfold partnerInfo
  rw [← resample i (fun H => 𝔼 z, coinInfo (mixed M m H) (mixed M m (update H i z)))]
  simpa only [update_idem] using h'

def visibleInfo (M : (X → Y) → Matrix R R ℂ) (m : X → Bool) : ℝ :=
  ∑ i, if m i then 0 else partnerInfo M m i

theorem information_budget (M : (X → Y) → Matrix R R ℂ) (hp : ∀ H, (M H).PosSemidef)
    (ht : ∀ H, (M H).trace.re ≤ 1) {r K : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (hb : ∀ m, hiddenEntropy M m ≤ K) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r, (∑ ω, L.weight ω * visibleInfo M ω.2.1) ≤ K/r := by
  have he (m) : 0 ≤ hiddenEntropy M m := expect_nonneg fun H _ =>
    entropy_nonneg (mixed_pos hp m H) (mixed_trace ht m H)
  have hf (m) := And.intro (he m) (hb m)
  refine exists_law_of_remaining (hiddenEntropy M) (visibleInfo M) hr hr'
    (mean_bounds _ hr.le (by linarith) hf).1
    (mean_bounds _ (by positivity) (by linarith) hf).2 ?_ ?_
  · intro m
    refine sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    · exact expect_nonneg fun H _ => expect_nonneg fun z _ =>
        coinInfo_nonneg (mixed_pos hp _ _) (mixed_pos hp _ _)
  · intro m
    refine sum_le_sum fun i _ => ?_
    cases h : m i with
    | true => simp
    | false => simpa using partnerInfo_gain M hp m i h

theorem trajectory_entropy {N d k b S : ℕ} [NeZero N] {J : Type} [Fintype J]
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (hd : d ≤ 2^S)
    (v : (Fin N → Fin N) → J → Fin d → ℂ)
    (F : (Circuit.TrajectoryRow (Fin N) (Fin d) (Fin k) b → ℂ) →ₗ[ℂ] (R → ℂ))
    (m : Fin N → Bool) (H : Fin N → Fin N) :
    let V := fun G => D.trajectoryMatrix (v G) (fun _ => G) F
    let M := fun G => V G * (V G).conjTranspose
    (∀ G, (M G).trace.re ≤ 1) →
    entropy (mixed M m H) ≤ S * log 2 + b * log ((N:ℝ)^2 + 1) + 1 := by
  intro V M ht
  have hp : ∀ H, (M H).PosSemidef := fun _ => Matrix.posSemidef_self_mul_conjTranspose _
  have hs := mixed_work_entropy_trace D hd v F m H
  have ht' := mixed_trace ht m H
  have hn : 0 ≤ (mixed M m H).trace.re := (mixed_pos hp m H).trace_nonneg.1
  have hc : 0 ≤ S * log 2 + b * log ((N:ℝ)^2 + 1) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by nlinarith [sq_nonneg (N:ℝ)])))
  have he : entropy (mixed M m H) = Circuit.workEntropy (mixedColumns V m H) := by
    rw [show mixed M m H = _ from mixed_gram V m H, entropy_work]
  rw [he]
  exact (le_add_of_nonneg_right hn).trans (hs.trans
    (add_le_add (mul_le_of_le_one_left hc ht') le_rfl))

/-- A finite sampling rate controls the summed information of the visible
partner coins. The work states may include all discarded registers of D.
This is the first inequality of (budget), with χ/2 on the left. -/
theorem trajectory_information {N d k b S : ℕ} [NeZero N] {J : Type} [Fintype J]
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (hd : d ≤ 2^S)
    (v : (Fin N → Fin N) → J → Fin d → ℂ)
    (F : (Circuit.TrajectoryRow (Fin N) (Fin d) (Fin k) b → ℂ) →ₗ[ℂ] (R → ℂ))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    let V := fun G => D.trajectoryMatrix (v G) (fun _ => G) F
    let M := fun G => V G * (V G).conjTranspose
    (∀ G, (M G).trace.re ≤ 1) →
    ∃ L : MaskLaw (Fin N) (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * visibleInfo M ω.2.1) ≤
        (S * log 2 + b * log ((N:ℝ)^2 + 1) + 1) / r := by
  intro V M ht
  have hp : ∀ H, (M H).PosSemidef := fun _ => Matrix.posSemidef_self_mul_conjTranspose _
  apply information_budget M hp ht hr hr'
  exact fun m => expect_le univ_nonempty fun H _ => trajectory_entropy D hd v F m H ht

end
end Collision.CubeRoot
