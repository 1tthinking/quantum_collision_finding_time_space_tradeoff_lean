module

public import Collision.CubeRootConvex
public import Collision.CubeRootJoint
import Mathlib.Tactic

/-! # The information lost by reading hidden sectors

For a fixed larger mask, the decrease in the entropy cost of pinching
pays for losses on the visible coordinates. The thinning argument then
removes the restriction to coordinates in the larger mask.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Function Sampling
open scoped ComplexOrder BigOperators
noncomputable section

variable {X Y R J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  (M : (X → Y) → Matrix R R ℂ) (hp : ∀ H, (M H).PosSemidef)
  (ht : ∀ H, (M H).trace = 1)

omit [DecidableEq R] in
theorem mixed_trace_one (ht : ∀ H, (M H).trace = 1) (D : X → Bool) (H : X → Y) :
    (mixed M D H).trace = 1 := trace_expect_one _ (fun _ => ht _)

private theorem masked_resample (D : X → Bool) (f : (X → Y) → ℝ) :
    (𝔼 H : X → Y, 𝔼 G : X → Y, f (fun i => if D i then G i else H i)) = 𝔼 H, f H := by
  let swap (p : (X → Y) × (X → Y)) :=
    ((fun i => if D i then p.2 i else p.1 i), (fun i => if D i then p.1 i else p.2 i))
  have inv : Involutive swap := by
    rintro ⟨H,G⟩
    ext i <;> simp [swap] <;> split <;> rfl
  let e := inv.toPerm
  have h := Fintype.expect_equiv e (fun p => f (swap p).1) (fun p => f p.1) (fun _ => rfl)
  have pair (g : (X → Y) × (X → Y) → ℝ) :
      (𝔼 p, g p) = 𝔼 H, 𝔼 G, g (H, G) := by
    simpa only [univ_product_univ] using expect_product univ univ g
  rw [pair, pair] at h
  simpa only [swap, Fintype.expect_const] using h

/-- Decrease in the mean entropy cost of a fixed pinching, measured
from the fully revealed table. -/
def savedCost (g : R → J) (D : X → Bool) : ℝ :=
  (𝔼 H, pinchCost g (M H)) - (𝔼 H, pinchCost g (mixed M D H))

def sectorBound (g : R → J) : ℝ :=
  𝔼 H, ∑ j, negMulLog (blockProb g (M H) j)

/-- This is half the quantity d for one pair of labels, averaged over
the table and the proposed partner label. -/
def partnerLoss (g : R → J) (D : X → Bool) (k : X) : ℝ :=
  𝔼 H, 𝔼 y, coinLoss g (mixed M D H) (mixed M D (update H k y))

include hp ht

theorem savedCost_bounds (g : R → J) (D : X → Bool) :
    0 ≤ savedCost M g D ∧ savedCost M g D ≤ sectorBound M g := by
  unfold savedCost
  constructor
  · rw [sub_nonneg, ← masked_resample D (fun H => pinchCost g (M H))]
    exact expect_le_expect fun H _ => pinchCost_convex g
      (fun G : X → Y => M (fun i => if D i then G i else H i)) (fun _ => hp _) (fun _ => ht _)
  · apply (sub_le_self _ (expect_nonneg fun H _ => entropy_pinch_lower g (mixed_pos hp D H))).trans
    exact expect_le_expect fun H _ => entropy_pinch_upper g (hp H) (by rw [ht]; rfl)

theorem partnerLoss_nonneg (g : R → J) (D : X → Bool) (k : X) : 0 ≤ partnerLoss M g D k :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => coinLoss_nonneg g
    (mixed_pos hp _ _) (mixed_pos hp _ _) (mixed_trace_one M ht _ _) (mixed_trace_one M ht _ _)

theorem partnerLoss_gain (g f : R → J) (hf : ∀ {i j}, f i = f j → g i = g j)
    (D : X → Bool) (k : X) (hk : D k = false) :
    partnerLoss M g D k ≤ increment (savedCost M f) k D := by
  have hu : update D k false = D := hk ▸ update_eq_self k D
  have h (H : X → Y) :
      (𝔼 a, 𝔼 z, coinLoss f (mixed M D (update H k a)) (mixed M D (update H k z))) ≤
        (𝔼 a, pinchCost f (mixed M D (update H k a))) -
          pinchCost f (mixed M (update D k true) H) := by
    rw [mixed_step, hu]
    exact coinLoss_le f (fun a => mixed M D (update H k a))
      (fun _ => mixed_pos hp _ _) (fun _ => mixed_trace_one M ht _ _)
  have h' := expect_le_expect (s := univ) fun H _ => h H
  rw [expect_sub_distrib, resample k (fun H => pinchCost f (mixed M D H))] at h'
  rw [increment, hu, savedCost, savedCost, sub_sub_sub_cancel_left]
  apply le_trans (b := partnerLoss M f D k)
  · exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => coinLoss_mono g f hf
      (mixed_pos hp _ _) (mixed_pos hp _ _) (mixed_trace_one M ht _ _) (mixed_trace_one M ht _ _)
  unfold partnerLoss
  rw [← resample k (fun H => 𝔼 z, coinLoss f (mixed M D H) (mixed M D (update H k z)))]
  simpa only [update_idem] using h'

variable (g : (X → Bool) → R → J)
  (href : ∀ {D F : X → Bool}, D ≤ F → ∀ {i j}, g F i = g F j → g D i = g D j)

def visibleLoss (D : X → Bool) : ℝ :=
  visibleCost (fun m => partnerLoss M (g m) m) D

include href in
theorem loss_interval {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
    (∫ t in r..2*r, mean (visibleLoss M g) t) ≤ mean (fun F => sectorBound M (g F)) (4*r) :=
  thinning_interval (fun D => partnerLoss M (g D) D) (fun F => savedCost M (g F)) _
    hr hr' (fun _ => partnerLoss_nonneg M hp ht _ _)
    (fun _ _ _ => savedCost_bounds M hp ht _ _)
    (fun _ _ h _ _ hk => partnerLoss_gain M hp ht _ _ (href h) _ _ hk)

include href in
theorem joint_information {r A B : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (hA : 0 < A) (hB : 0 < B) (ha : ∀ m, hiddenEntropy M m ≤ A)
    (hb : mean (fun F => sectorBound M (g F)) (4*r) ≤ B*r) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * visibleInfo M ω.2.1) ≤ 2*A/r ∧
      (∑ ω, L.weight ω * visibleLoss M g ω.2.1) ≤ 2*B := by
  refine exists_joint_law (hiddenEntropy M) _ _ hr hr' hA hB ?_ ?_ ?_ ?_
    ((loss_interval M hp ht g href hr hr').trans hb)
  · intro m
    refine ⟨expect_nonneg (fun H _ => entropy_nonneg (mixed_pos hp m H) ?_), ha m⟩
    rw [mixed_trace_one M ht]
    exact le_rfl
  · intro m
    refine sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    · exact expect_nonneg fun H _ => expect_nonneg fun z _ =>
        coinInfo_nonneg (mixed_pos hp _ _) (mixed_pos hp _ _)
  · intro m
    refine sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    · exact partnerLoss_nonneg M hp ht _ _ _
  · intro m
    refine sum_le_sum fun i _ => ?_
    cases h : m i with
    | true => simp
    | false => simpa using partnerInfo_gain M hp m i h

end
end Collision.CubeRoot
