module

public import Collision.CubeRootPhysicalColumns
import Mathlib.Tactic

/-! # The record distribution of the weighted sign tape

The parallelogram identity expresses the mass of a sign-tagged slot as
the mean of its prequery and postquery masses. This works after any
linear combination of tables. Consequently each term in the record
distribution of a trajectory is a mixture of ordinary stopped circuits.
-/

@[expose] public section
namespace Collision
open Finset Real
noncomputable section

variable {X Y Q B A : Type} [Fintype Q] [Fintype B] [Fintype A] {b n t : ℕ}

namespace CubeRoot.PhaseBasis

theorem tag_mixture [DecidableEq Y] {O : Query X Y Q} {m : ℕ} (P : PhaseBasis O m)
    (c : A → ℂ) (v : A → Q → ℂ) (H : A → X → Y) :
    let u := ∑ a, c a • P.tag (H a) (v a)
    2 * (∑ q, ∑ y, ‖u q y‖^2) =
      mass (∑ a, c a • v a) + mass (∑ a, c a • shiftAt O (H a) (v a)) := by
  intro u
  obtain ⟨hin,hout⟩ := P.read_combination c H v
  rw [← P.iso (∑ a, c a • v a), ← P.iso (∑ a, c a • shiftAt O (H a) (v a)), ← hin, ← hout]
  change _ = mass (tagSum u) + mass (tagDiff u)
  rw [mass, mass, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_option, Fintype.sum_bool, tagSum, tagDiff]
  cases he : O.address q with
  | none =>
    have hs (s : Bool) : u q (some s) = 0 := by simp [u,tag,label,he]
    simp only [hs, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
    ring
  | some i =>
    have hs : u q none = 0 := by simp [u,tag,label,he]
    rw [hs, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, zero_add,
      parallelogram_law_with_norm ℂ]
    ring

end CubeRoot.PhaseBasis

namespace Circuit
open CubeRoot

/-- Sum a scalar over the queries of an interval, with each summand
receiving the preceding prefix of the interval and the query itself. -/
def querySum (f : ∀ n, Circuit X Y Q B n → Query X Y Q → ℝ) :
    {n : ℕ} → Circuit X Y Q B n → ℝ
  | _, .start => 0
  | _, .step D O _ => D.querySum f + f _ D O

variable (D : Circuit X Y Q B n)

theorem querySum_sum (f : A → ∀ k, Circuit X Y Q B k → Query X Y Q → ℝ) :
    (∑ a, D.querySum (f a)) = D.querySum (fun k D' O => ∑ a, f a k D' O) := by
  induction D with
  | start => simp [querySum]
  | step D O K ih => rw [querySum]; simp only [querySum, sum_add_distrib, ih]

theorem querySum_mul (c : ℝ) (f : ∀ k, Circuit X Y Q B k → Query X Y Q → ℝ) :
    c * D.querySum f = D.querySum (fun k D' O => c * f k D' O) := by
  induction D with
  | start => simp [querySum]
  | step D O K ih => rw [querySum, querySum, mul_add, ih]

theorem querySum_le (f : ∀ k, Circuit X Y Q B k → Query X Y Q → ℝ) {M : ℝ}
    (h : ∀ k, k < n → ∀ D' O, f k D' O ≤ M) : D.querySum f ≤ n * M := by
  induction D with
  | start => simp [querySum]
  | @step k D O K ih =>
    rw [querySum, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih fun j hj => h j (by omega)) (h k (by omega) D O)

/-- The total squared mass of a combination at the current prefix. -/
def combinationMass (init : B → Q → ℂ) (c : A → ℂ) (H : A → X → Y) :=
  ∑ h, mass (∑ a, c a • D.run init (H a) h)

/-- Stop immediately after a query, with one deterministic outcome. -/
def identityInstrument [DecidableEq B] (k₀ : B) : Instrument Q Q B where
  map k := if k = k₀ then LinearMap.id else 0
  trace_le v := by
    rw [sum_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk,mass]
    · simp

section Stop
variable [DecidableEq B] (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (k₀ : B)

/-- A mixture of stopped circuits with weights fixed by the trajectory
normalization. The weights total two thirds for the empty interval. -/
def stopMean (f : ∀ k, Circuit X Y Q B k → ℝ) :=
  (1/3:ℝ) * (f t L + f (t+b) (L.append D)) +
    1 / (6*(b:ℝ)) * D.querySum (fun n D' O =>
      f (t+n) (L.append D') + f (t+n+1) ((L.append D').step O (identityInstrument k₀)))

theorem stopMean_sum (f : A → ∀ k, Circuit X Y Q B k → ℝ) :
    (∑ a, L.stopMean D k₀ (f a)) = L.stopMean D k₀ (fun k L' => ∑ a, f a k L') := by
  simp only [stopMean, sum_add_distrib, ← Finset.mul_sum, querySum_sum]

theorem stopMean_mul (c : ℝ) (f : ∀ k, Circuit X Y Q B k → ℝ) :
    c * L.stopMean D k₀ f = L.stopMean D k₀ (fun k L' => c * f k L') := by
  rw [stopMean, stopMean, mul_add, mul_left_comm c, mul_left_comm c (1 / _),
    querySum_mul]
  simp only [mul_add]

theorem stopMean_le (f : ∀ k, Circuit X Y Q B k → ℝ) {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ k, k ≤ t+b → ∀ L', f k L' ≤ M) : L.stopMean D k₀ f ≤ M := by
  unfold stopMean
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (h t (by omega) L) (h _ le_rfl _)) (by norm_num))
    (mul_le_mul_of_nonneg_left (D.querySum_le _ (M := M+M)
      (fun n hn _ _ => add_le_add (h _ (by omega) _) (h _ (by omega) _))) (by positivity))) ?_
  by_cases hb : b = 0
  · simp only [hb, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    linarith
  apply le_of_eq
  field_simp
  ring

end Stop

variable (c : A → ℂ) (v : A → Q → ℂ) (H : A → X → Y)

/-- Both sides of a single query, before applying its instrument. -/
def prePost (O : Query X Y Q) :=
  ∑ u, (mass (∑ a, c a • D.runSegment (v a) (H a) u) +
    mass (∑ a, c a • shiftAt O (H a) (D.runSegment (v a) (H a) u)))

variable [Fintype Y] [DecidableEq Y] {m : ℕ}

private theorem slot_mixture (O : Query X Y Q) (K : Instrument Q Q B)
    (β : Fin (n+1) → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (s : Fin (n+1) → Q → Y → Bool)
    (P : PhaseBasis O m) (hβ : P.encode = β (Fin.last n)) (hs : P.sign = s (Fin.last n)) :
    2 * (∑ p : Outcomes B n × Q × Option Bool, ‖∑ a, c a •
      signTape Y Q B (n+1) β s ((D.step O K).tape (v a) (H a)) (.inr p)‖^2) =
      D.prePost c v H O := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, prePost]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  have he (a : A) (q : Q) (y : Option Bool) :
      signTape Y Q B (n+1) β s ((D.step O K).tape (v a) (H a)) (.inr (u,q,y)) =
        P.tag (H a) (D.runSegment (v a) (H a) u) q y := by
    rw [D.signTape_last O K β s (v a) (H a) (by rw [← hβ]; exact P.sector (H a)), ← hβ, ← hs]
    rfl
  simpa only [he, Finset.sum_apply, Pi.smul_apply] using
    P.tag_mixture c (fun a => D.runSegment (v a) (H a) u) H

private def validBasis (m : ℕ) (O : Query X Y Q) (β : (Q → ℂ) →ₗ[ℂ] (Q → ℂ))
    (s : Q → Y → Bool) := ∃ P : PhaseBasis O m, P.encode = β ∧ P.sign = s

private theorem tape_mixture (b m : ℕ) (β : Fin n → (Q → ℂ) →ₗ[ℂ] (Q → ℂ))
    (s : Fin n → Q → Y → Bool) (hok : ∀ j, validBasis m (D.queryAt j) (β j) (s j)) :
    (∑ r, (tapeScale b r)^2 * ‖∑ a, c a • signTape Y Q B n β s (D.tape (v a) (H a)) r‖^2) =
      (1/3:ℝ) * mass (∑ a, c a • v a) +
        1 / (6*(b:ℝ)) * D.querySum (fun _ D' O => D'.prePost c v H O) := by
  induction D with
  | start =>
    change (∑ q : Q, ((√3)⁻¹)^2 * ‖∑ a, c a • v a q‖^2) = _ + _ * 0
    simp only [mass, Finset.sum_apply, Pi.smul_apply, ← Finset.mul_sum, inv_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_zero, add_zero, one_div]
  | @step k D O K ih =>
    have hp (j : Fin k) : validBasis m (D.queryAt j) (β j.castSucc) (s j.castSucc) := by
      simpa only [queryAt_castSucc] using hok j.castSucc
    have hl : validBasis m O (β (Fin.last k)) (s (Fin.last k)) := by
      simpa only [queryAt_last] using hok (Fin.last k)
    obtain ⟨P,hβ,hs⟩ := hl
    change (∑ r : TapeRow Bool Q B k ⊕ (Outcomes B k × Q × Option Bool),
      (tapeScale (n := k+1) b r)^2 * ‖∑ a, c a • signTape Y Q B (k+1) β s
        ((D.step O K).tape (v a) (H a)) r‖^2) = _
    rw [Fintype.sum_sum_type, querySum, mul_add, ← add_assoc]
    apply congrArg₂ (· + ·)
    · exact ih _ _ hp
    · simp only [tapeScale, inv_pow, sq_sqrt (by positivity : 0 ≤ 3*(b:ℝ)), ← Finset.mul_sum]
      rw [← D.slot_mixture c v H O K β s P hβ hs, one_div,
        show 6*(b:ℝ) = 2*(3*(b:ℝ)) by ring, mul_inv]
      ring

omit [Fintype Y] [DecidableEq Y] in
private theorem mixture_scale (w : A → ℂ) (s : ℝ) :
    ‖∑ a, c a • (s • w a)‖^2 = s^2 * ‖∑ a, c a • w a‖^2 := by
  simp only [smul_comm (c _) s, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- A linear combination of weighted trajectories has exactly the
input, final and pre/post-query mixture of squared masses. -/
theorem signRows_mixture (P : ∀ j, PhaseBasis (D.queryAt j) m) :
    mass (∑ a, c a • signRows Y Q B n (fun j => (P j).encode) (fun j => (P j).sign)
      (D.trajectory (v a) (H a))) =
      (1/3:ℝ) * (mass (∑ a, c a • v a) + ∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)) +
      1 / (6*(n:ℝ)) * D.querySum (fun _ D' O => D'.prePost c v H O) := by
  rw [mass, Fintype.sum_sum_type, mul_add, add_right_comm]
  apply congrArg₂ (· + ·)
  · refine Eq.trans ?_ (D.tape_mixture c v H n m (fun j => (P j).encode)
      (fun j => (P j).sign) (fun j => ⟨P j, rfl, rfl⟩))
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
    exact mixture_scale c (fun a => signTape Y Q B n (fun j => (P j).encode)
      (fun j => (P j).sign) (D.tape (v a) (H a)) i) (tapeScale n i)
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mass, Finset.mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_apply, Finset.sum_apply]
    have he := mixture_scale c (fun a => D.runSegment (v a) (H a) u q) (√3)⁻¹
    rw [inv_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
    rw [one_div]
    exact he

omit [Fintype Y] [DecidableEq Y] in
private theorem splitCombination (L : Circuit X Y Q B t) (init : B → Q → ℂ)
    (f : A → (Q → ℂ) → Q → ℂ) :
    (∑ h, mass (∑ a, c a • f a ((L.append D).run init (H a) h))) =
      ∑ h, ∑ u, mass (∑ a, c a • f a (D.runSegment (L.run init (H a) h) (H a) u)) := by
  let F := fun r : History B t × Outcomes B n =>
    mass (∑ a, c a • f a (D.runSegment (L.run init (H a) r.1) (H a) r.2))
  refine Eq.trans ?_ (((splitHistory B t n).sum_comp F).trans (Fintype.sum_prod_type F))
  have hs (G : X → Y) (h : History B (t+n)) :
      (L.append D).run init G h = D.runSegment (L.run init G (splitHistory B t n h).1) G
        (splitHistory B t n h).2 :=
    (congrFun ((L.append D).twoOracle_same init t G) h).symm.trans
      (L.append_twoOracle D init G G h)
  simp only [hs,F]

omit [Fintype Y] [DecidableEq Y] in
theorem combinationMass_append (L : Circuit X Y Q B t) (init : B → Q → ℂ) :
    (L.append D).combinationMass init c H =
      ∑ h, ∑ u, mass (∑ a, c a • D.runSegment (L.run init (H a) h) (H a) u) :=
  D.splitCombination c H L init (fun _ w => w)

omit [Fintype Y] [DecidableEq Y] in
private theorem combinationMass_post [DecidableEq B] (O : Query X Y Q) (k₀ : B)
    (init : B → Q → ℂ) :
    (D.step O (identityInstrument k₀)).combinationMass init c H =
      ∑ h, mass (∑ a, c a • shiftAt O (H a) (D.run init (H a) h)) := by
  change (∑ p : History B n × B, mass (∑ a, c a •
    (identityInstrument k₀).map p.2 (shiftAt O (H a) (D.run init (H a) p.1)))) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single k₀]
  · simp [identityInstrument]
  · intro k _ hk
    simp [identityInstrument, hk, mass]
  · simp

omit [Fintype Y] [DecidableEq Y] in
theorem prePost_sum [DecidableEq B] (L : Circuit X Y Q B t) (init : B → Q → ℂ)
    (O : Query X Y Q) (k₀ : B) :
    (∑ h, D.prePost c (fun a => L.run init (H a) h) H O) =
      (L.append D).combinationMass init c H +
      ((L.append D).step O (identityInstrument k₀)).combinationMass init c H := by
  rw [D.combinationMass_append c H L init, combinationMass_post,
    D.splitCombination c H L init (fun a => shiftAt O (H a))]
  simp only [prePost, sum_add_distrib]

end Circuit

namespace CubeRoot
open Circuit

variable {N d k : ℕ} (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

theorem phaseRows_mixture (c : A → ℂ) (v : A → Fin d → ℂ) (H : A → Table N) :
    mass (∑ a, c a • phaseRows D P (D.trajectory (v a) (H a))) =
      (1/3:ℝ) * (mass (∑ a, c a • v a) + ∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)) +
      1 / (6*(b:ℝ)) * D.querySum (fun _ D' O => D'.prePost c v H O) :=
  D.signRows_mixture c v H P

/-- Summing over all histories at the cut identifies the trajectory
mixture with a weighted sum of masses of actual circuits. -/
theorem trajectoryColumns_mixture (c : A → ℂ) (H : A → Table N) (k₀ : Fin k) :
    (∑ h, mass (∑ a, c a • fun r => trajectoryColumns L D init P (H a) r h)) =
      L.stopMean D k₀ (fun _ L' => L'.combinationMass init c H) := by
  change (∑ h, mass (∑ a, c a •
    phaseRows D P (D.trajectory (L.run init (H a) h) (H a)))) = _
  simp only [phaseRows_mixture, sum_add_distrib, ← Finset.mul_sum, querySum_sum,
    stopMean, prePost_sum _ _ _ _ _ _ k₀]
  rw [D.combinationMass_append c H L init]
  rfl

end CubeRoot
end
end Collision
