module

public import Collision.CubeRootRecordCount
public import Collision.CubeRootRecordFit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Charging the mass of the clipped targets

The data available before fitting consist of the coins, the visible part
of the database and the sampled records. At each retained data value we
use the conditional law of the unobserved hidden records as the scales.
We charge the discarded outcomes to the two tails, and the others to the
best list of sparse predictions.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real Function PartialCompression LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B I K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] [Fintype I] [Fintype K] {t T : ℕ} {c m ε ρ θ : ℝ}

abbrev Data (X Y : Type) := Coins X × Database X Y × Database X Y

def outside (ω : Coins X) (D : Database X Y) : Database X Y :=
  fun i => if ω.2 i then none else D i

def sampled (z : Draw X Y) : Database X Y :=
  fun i => if thin z.1.2 z.1.1 i then z.2 i else none

def observe (z : Draw X Y) : Data X Y := (z.1, outside z.1 z.2, sampled z)

/-- A recorded label is predicted only at a hidden, unsampled address. -/
def target (z : Draw X Y) (i : X) : Option Y :=
  if z.1.2 i && !(z.1.1 i) then z.2 i else none

def outcome (z : Draw X Y) (i : X) (y : Option Y) : ℝ :=
  if target z i = y then 1 else 0

def probability (w : Draw X Y → ℝ) (g : Data X Y) (i : X) (y : Option Y) : ℝ :=
  conditionalCount w (fun z => outcome z i y) observe g

def nonblank (w : Draw X Y → ℝ) (g : Data X Y) (i : X) (y : Y) :=
  probability w g i (some y)

omit [Fintype X] [DecidableEq X] [Fintype Y] in
private theorem outcome_sum (z : Draw X Y) (i : X) (s : Finset Y) :
    ∑ y ∈ s, outcome z i (some y) = (target z i).elim 0 (fun y => if y ∈ s then 1 else 0) := by
  cases h : target z i <;> simp [outcome, h]

omit [DecidableEq X] [Fintype Y] in
private theorem target_count (z : Draw X Y) (L : X → Finset Y) :
    ∑ i, ∑ y ∈ L i, outcome z i (some y) ≤ nHidden z := by
  simp_rw [outcome_sum]
  have he : nHidden z = ∑ i, if z.2 i ≠ none ∧ z.1.2 i = true then (1:ℝ) else 0 := by
    simp [nHidden, recordCount, active, filter_filter]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  cases h : z.2 i <;> cases hf : z.1.2 i <;> cases ha : z.1.1 i <;>
    simp [target, h, hf, ha]
  split <;> simp

omit [DecidableEq X] [Fintype Y] in
private theorem target_le_hits (z : Draw X Y) (L : X → Finset Y) :
    ∑ i, ∑ y ∈ L i, outcome z i (some y) ≤ listHits (mask z.1) z.2 L := by
  simp_rw [outcome_sum]
  rw [listHits, mask, sum_filter]
  refine sum_le_sum fun i _ => ?_
  cases h : z.2 i <;> cases hf : z.1.2 i <;> cases ha : z.1.1 i <;>
    simp [target, h, hf, ha] <;> split <;> simp

variable (w : Draw X Y → ℝ) (hw : ∀ z, 0 ≤ w z)

include hw in
theorem probability_nonneg (g : Data X Y) (i : X) (y : Option Y) :
    0 ≤ probability w g i y :=
  div_nonneg (sum_nonneg fun z _ => mul_nonneg (hw z)
    (by simp only [outcome]; split <;> simp)) (sum_nonneg fun z _ => hw z)

include hw in
theorem nonblank_row (g : Data X Y) (i : X) : ∑ y, nonblank w g i y ≤ 1 := by
  let S := univ.filter fun z => observe z = g
  have hm : 0 ≤ ∑ z ∈ S, w z := sum_nonneg fun z _ => hw z
  simp only [nonblank, probability, conditionalCount, ← sum_div]
  rw [sum_comm]
  refine le_trans ?_ (div_self_le_one (∑ z ∈ S, w z))
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) hm
  rw [← mul_sum, outcome_sum]
  apply mul_le_of_le_one_right (hw z)
  cases target z i <;> simp

include hw in
theorem nonblank_total (g : Data X Y) :
    ∑ i, ∑ y, nonblank w g i y ≤ conditionalCount w nHidden observe g := by
  simp only [nonblank, probability, conditionalCount, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun z _ => hw z)
  simp_rw [sum_comm (s := (univ : Finset Y))]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (target_count z (fun _ => univ)) (hw z)

/-- Equality of the target masses and the weighted hit counts. -/
theorem badMass_eq (Ymat : Data X Y → X → Option Y → Matrix I K ℂ)
    (hY : ∀ g i y, hs (Ymat g i (some y)) =
      ∑ z with observe z = g, w z * outcome z i (some y)) (c m : ℝ) :
    ∑ g, recordBadMass (Ymat g) (probability w g) c m =
      ∑ z, w z * ∑ i, ∑ y ∈ badLabels c m (nonblank w (observe z)) i, outcome z i (some y) := by
  let f (g : Data X Y) (z : Draw X Y) :=
    w z * ∑ i, ∑ y ∈ badLabels c m (nonblank w g) i, outcome z i (some y)
  calc
    _ = ∑ g, ∑ z with observe z = g, f g z := by
      refine sum_congr rfl fun g _ => ?_
      rw [recordBadMass]
      simp only [f, hY, mul_sum]
      rw [sum_comm (s := univ.filter (fun z => observe z = g))]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ g, ∑ z with observe z = g, f (observe z) z :=
      sum_congr rfl fun g _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := by
      simpa only [mem_univ, filter_true] using
        sum_fiberwise_eq_sum_filter univ univ observe (fun z => f (observe z) z)

private def proposal (m : ℝ) {s : ℕ} (ω : Coins X) (D : Database X Y)
    (z : SparseString X Y s) : X → Y → ℝ :=
  let g := (ω, outside ω D, z.val)
  if 16*m < conditionalCount w nHidden observe g then 0 else nonblank w g

private def guess (a : ℝ) (z : Draw X Y) : SparseString X Y ⌊a⌋₊ :=
  if h : (active (sampled z)).card ≤ ⌊a⌋₊ then ⟨sampled z,h⟩ else ⟨fun _ => none, by simp⟩

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem guess_eq {a : ℝ} {z : Draw X Y} (h : nSample z ≤ a) :
    (guess a z).val = sampled z := by
  have he : active (sampled z) =
      (active z.2).filter (fun i => thin z.1.2 z.1.1 i) := by
    ext i
    cases hi : thin z.1.2 z.1.1 i <;> simp [sampled, hi, active]
  have hc : (active (sampled z)).card ≤ ⌊a⌋₊ := he.symm ▸ Nat.le_floor h
  simp [guess, hc]

private theorem proposal_local {s : ℕ} (m : ℝ) (ω : Coins X) (D : Database X Y)
    (i : X) (hi : i ∈ mask ω) (b : Option Y) :
    proposal w m (s := s) ω (update D i b) = proposal w m ω D := by
  have he : outside ω (update D i b) = outside ω D := by
    have hi' : ω.2 i = true := (mem_filter.mp hi).2
    funext j
    by_cases hj : j = i <;> simp [outside, hj, hi', update_of_ne]
  funext z
  simp only [proposal, he]

private def hitCost (c m ε : ℝ) (z : Draw X Y) :=
  listHits (mask z.1) z.2 (badLabels c m (proposal w m z.1 z.2 (guess (8*(ε*m)) z)))

private theorem charge (c m ε : ℝ) (z : Draw X Y) :
    (∑ i, ∑ y ∈ badLabels c m (nonblank w (observe z)) i, outcome z i (some y)) ≤
      hitCost w c m ε z + if 8*(ε*m) < nSample z ∨
        16*m < conditionalCount w nHidden observe (observe z) then nHidden z else 0 := by
  split
  · have h : 0 ≤ hitCost w c m ε z := by
      refine sum_nonneg fun i _ => ?_
      cases z.2 i <;> simp only [Option.elim_none, Option.elim_some]
      · exact le_rfl
      · split <;> simp
    exact (target_count z _).trans (le_add_of_nonneg_left h)
  · rename_i h
    rw [add_zero]
    have he : proposal w m z.1 z.2 (guess (8*(ε*m)) z) = nonblank w (observe z) := by
      rw [proposal, guess_eq (le_of_not_gt (not_or.mp h).1)]
      exact ite_eq_right (not_or.mp h).2
    rw [hitCost, he]
    exact target_le_hits z _

omit [Fintype Y] [DecidableEq Y] in
theorem coinWeight_sum (ρ θ : ℝ) : ∑ ω : Coins X, coinWeight ρ θ ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [coinWeight, ← mul_sum, weight_sum, mul_one]

omit [Fintype Y] [DecidableEq Y] in
theorem coinWeight_marginal (ρ θ : ℝ) (i : X) :
    (∑ ω : Coins X, if i ∈ mask ω then coinWeight ρ θ ω else 0) = ρ := by
  let f (j : X) (b : Bool) := if j = i then (if b then ρ else 0) else (if b then ρ else 1-ρ)
  have h (j : X) : (∑ b, f j b) = if j = i then ρ else 1 := by
    by_cases hj : j = i <;> simp [f, hj]
  have h1 (D : X → Bool) :
      (if D i then Sampling.weight ρ D else 0) = ∏ j, f j (D j) := by
    cases hi : D i
    · exact (prod_eq_zero (mem_univ i) (by simp [f, hi])).symm
    · simp only [Sampling.weight, ite_true]
      exact prod_congr rfl fun j _ => by by_cases hj : j = i <;> simp [f, hj, hi]
  rw [Fintype.sum_prod_type]
  simp only [mask, mem_filter, mem_univ, true_and, coinWeight, ← mul_ite_zero, h1,
    ← mul_sum, ← Fintype.prod_sum f, h, Fintype.prod_ite_eq', ← sum_mul, weight_sum, one_mul]

variable [Nonempty Y] (P : Circuit X Y Q B t) (init : B → Q → ℂ)

omit [Nonempty Y] [DecidableEq Y] in
theorem draw_weighted_sum (ρ θ : ℝ) (f : Draw X Y → ℝ) :
    ∑ z, drawWeight P init ρ θ z * f z =
      (∑ ω, coinWeight ρ θ ω * ∑ h, ∑ D,
        f (ω,D) * ‖encode (mask ω).toList (HiddenDatabase.state P init h) D‖^2) /
      Fintype.card (X → Y) := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_comm (s := (univ : Finset (History B t))), mul_sum, sum_div]
  refine sum_congr rfl fun D _ => ?_
  rw [drawWeight, massAt, ← mul_sum]
  ring

omit [Nonempty Y] in
include hw in
private theorem proposal_bounds (hm : 0 < m) {s : ℕ} (ω : Coins X)
    (D : Database X Y) (z : SparseString X Y s) :
    (∀ i y, 0 ≤ proposal w m ω D z i y) ∧
    (∀ i, ∑ y, proposal w m ω D z i y ≤ 1) ∧
    (∑ i, ∑ y, proposal w m ω D z i y ≤ 16*m) := by
  unfold proposal
  split
  · simp [hm.le]
  · rename_i h
    exact ⟨fun i y => probability_nonneg w hw _ i (some y), nonblank_row w hw _,
      (nonblank_total w hw _).trans (le_of_not_gt h)⟩

set_option maxHeartbeats 750000 in
include hw in
private theorem hitCost_bound (hi : ∑ b, mass (init b) ≤ 1) (hc : 0 < c) (hm : 0 < m)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ε : ℝ) :
    ∑ z, drawWeight P init ρ θ z * hitCost w c m ε z ≤
      ⌊8*(ε*m)⌋₊ * log (Fintype.card X * (Fintype.card Y : ℝ) + 1) +
        (t : ℝ) * (16 * √((exp 1 - 1) * (17 / c)) * ρ) := by
  rw [draw_weighted_sum]
  exact clipped_lists_bound P init hi (coinWeight ρ θ)
    (fun _ => mul_nonneg (weight_nonneg hθ hθ' _) (weight_nonneg hρ hρ' _))
    (coinWeight_sum ρ θ) mask ρ hρ (coinWeight_marginal ρ θ)
    (proposal w m (s := ⌊8*(ε*m)⌋₊)) (proposal_local w m) hc hm
    (fun ω D z => (proposal_bounds w hw hm ω D z).1)
    (fun ω D z => (proposal_bounds w hw hm ω D z).2.1)
    (fun ω D z => (proposal_bounds w hw hm ω D z).2.2)
    (fun ω D => guess (8*(ε*m)) (ω,D))

set_option maxHeartbeats 750000 in
/-- Cost of the bad labels for an actual executed prefix. The targets are
identified by their measured squared masses, including both the probability
of the sample data and that of the target record. -/
theorem recordBadMass_bound (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε) (hc : 0 < c)
    (Ymat : Data X Y → X → Option Y → Matrix I K ℂ)
    (hY : ∀ g i y, hs (Ymat g i (some y)) =
      ∑ z with observe z = g, drawWeight P init ρ θ z * outcome z i (some y)) :
    ∑ g, recordBadMass (Ymat g) (probability (drawWeight P init ρ θ) g) c m ≤
      ⌊8*(ε*m)⌋₊ * log (Fintype.card X * (Fintype.card Y : ℝ) + 1) +
        (t : ℝ) * (16 * √((exp 1 - 1) * (17 / c)) * ρ) + 24 := by
  have hρ1 : ρ ≤ 1 :=
    hρ'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have hθ1 : θ ≤ 1 := by linarith
  have hm' : 0 < m := by
    have hT : 0 < (T:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le hscale) (by positivity)
    rw [hm]; positivity
  have hw' := drawWeight_nonneg P init hρ hρ1 hθ hθ1
  have hh := hitCost_bound _ hw' P init hi hc hm' hρ hρ1 hθ hθ1 ε
  have ht' := prefix_exceptional_mass P init hi ht he he' hscale hm hρ hρ' hθ hθ' observe
  rw [badMass_eq _ Ymat hY]
  apply le_trans _ (add_le_add hh ht')
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (charge _ _ _ _ _) (hw' z)

private theorem scaled_charge {N : ℕ} (hN : 1 ≤ N) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) :
    ⌊8*(ε*m)⌋₊ * log (N * (N : ℝ) + 1) +
      (t : ℝ) * (16 * √((exp 1 - 1) * (17 / ε⁻¹^2)) * ρ) + 24 ≤
      1024 * log (2*N) * (ε*m) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have ht1 : 1 ≤ (T:ℝ) := hscale.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) (pow_le_one₀ he.le (by linarith)))
  have hem : 1 ≤ ε*m := by
    rw [hm, ← mul_assoc, ← pow_succ']
    exact hscale.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one he.le (by linarith) (by decide)) (Nat.cast_nonneg _))
  have hl : 1/2 ≤ log (2*N) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    exact le_trans (by linarith : 1/2 ≤ log 2) (log_le_log (by norm_num) (by linarith))
  have hl' : log (N * (N:ℝ) + 1) ≤ 2 * log (2*N) := by
    have h := log_le_log (by positivity : 0 < N * (N:ℝ) + 1)
      (show N * (N:ℝ) + 1 ≤ (2*N)^2 by nlinarith)
    rw [log_pow] at h
    exact_mod_cast h
  have hlog : (⌊8*(ε*m)⌋₊:ℝ) * log (N * (N:ℝ) + 1) ≤ 8*(ε*m)*(2 * log (2*N)) :=
    mul_le_mul (Nat.floor_le (by linarith)) hl' (log_nonneg (by nlinarith)) (by linarith)
  have hs : √((exp 1 - 1)*(17/ε⁻¹^2)) ≤ 6*ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [inv_pow, div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right exp_one_lt_three.le (sq_nonneg ε),
      sq_nonneg ε]
  have hq : (t:ℝ) * (16 * √((exp 1 - 1)*(17/ε⁻¹^2)) * ρ) ≤ 384 * (ε*m) := by
    have ht' : (t:ℝ) ≤ 2*(T:ℝ) := by
      have h : (t:ℝ) ≤ (T:ℝ)+1 := by exact_mod_cast ht
      linarith
    rw [hm]
    exact (mul_le_mul ht' (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16))
      hρ' hρ (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  have hfinal := mul_le_mul_of_nonneg_right hl (zero_le_one.trans hem)
  linarith only [hem, hlog, hq, hfinal]

/-- With equally many addresses and labels, and cap parameter `ε⁻²`,
the total clipping charge has the required `εm` scale up to a logarithm. -/
theorem recordBadMass_scaled (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε)
    (Ymat : Data X Y → X → Option Y → Matrix I K ℂ)
    (hY : ∀ g i y, hs (Ymat g i (some y)) =
      ∑ z with observe z = g, drawWeight P init ρ θ z * outcome z i (some y)) :
    ∑ g, recordBadMass (Ymat g) (probability (drawWeight P init ρ θ) g) (ε⁻¹^2) m ≤
      1024 * log (2 * Fintype.card Y) * (ε*m) := by
  apply (recordBadMass_bound P init hi ht he he' hscale hm hρ hρ' hθ hθ'
    (by positivity : 0 < ε⁻¹^2) Ymat hY).trans
  rw [hcard]
  exact scaled_charge (Nat.succ_le_of_lt Fintype.card_pos) ht he he' hscale hm hρ hρ'

end
end Collision.CubeRoot.Records
