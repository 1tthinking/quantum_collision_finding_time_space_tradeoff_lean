module

public import Collision.CubeRootTails
public import Collision.CubeRootLists
import Mathlib.Tactic

/-! # Record counts on an executed prefix

An active query changes at most one record. The distribution of hidden
records is unchanged by compressing the remaining cells, so a single
distribution of complete records can be used to bound both tails.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Function PartialCompression HiddenDatabase QueryBound
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] {t T : ℕ}

def active (D : Database X Y) : Finset X := univ.filter fun i => D i ≠ none

omit [Fintype Y] [Nonempty Y] in
private theorem active_update (D : Database X Y) (i : X) (a : Option Y) :
    (active D).card ≤ (active (update D i a)).card + 1 := by
  have h : active D ⊆ insert i (active (update D i a)) := by
    intro j hj
    by_cases he : j = i
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (by simpa [active, update_of_ne he] using hj))
  exact (card_le_card h).trans (card_insert_le ..)

private theorem after_query_zero (O : Query X Y Q) (v : (X → Y) → Wave Q)
    (hv : ∀ D, t < (active D).card → encode univ.toList v D = 0)
    (D : Database X Y) (hD : t+1 < (active D).card) :
    encode univ.toList (fun H => permute (O.perm H) (v H)) D = 0 := by
  have hz (i : Option X) :
      addressSector O i (encode univ.toList (fun H => permute (O.perm H) (v H)) D) = 0 := by
    rw [← encode_map]
    cases i with
    | none =>
      have hs (H : X → Y) : addressSector O none (permute (O.perm H) (v H)) =
          addressSector O none (v H) := by
        ext q
        by_cases he : O.address q = none <;> simp [he, permute, Query.perm]
      simp_rw [hs]
      rw [encode_map, hv D (by omega), map_zero]
    | some i =>
      rw [encoded_query, ite_eq_left (mem_univ i)]
      have hv' (a : Option Y) :
          encode univ.toList (fun H => addressSector O (some i) (v H)) (update D i a) = 0 := by
        rw [encode_map, hv _ (by have := active_update D i a; omega), map_zero]
      simp only [HiddenDatabase.queryAt, hv']
      have hc : QueryBound.comp (0 : Cell Y (Wave Q)) = 0 :=
        norm_eq_zero.mp (by rw [norm_comp, norm_zero])
      have hq : query (fun a => ⇑(shiftLabel O a)) (0 : Cell Y (Wave Q)) = 0 := by
        have he : controlled (fun a => ⇑(shiftLabel O a)) (0 : Cell Y (Wave Q)) = 0 := by
          ext a; simp [controlled]
        rw [query, hc, he, hc]
      exact congrArg (fun w : Cell Y (Wave Q) => w (D i)) hq
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← sectorDecomposition O]
  simp [hz]

private def branch (K : Instrument Q Q B) (b : B) : Wave Q →ₗ[ℝ] Wave Q :=
  ((WithLp.linearEquiv 2 ℝ (Q → ℂ)).symm.toLinearMap.comp ((K.map b).restrictScalars ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (Q → ℂ)).toLinearMap

/-- A fully compressed history has at most one nonblank per oracle slot. -/
theorem prefix_support (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (h : History B t) (D : Database X Y) (hD : t < (active D).card) :
    encode univ.toList (state P init h) D = 0 := by
  induction P generalizing D with
  | start =>
    obtain ⟨i, hi⟩ := card_pos.mp hD
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    exact constant_recorded_zero univ.toList univ.nodup_toList i (by simp)
      (WithLp.toLp 2 (init h) : Wave Q) D y hy
  | @step n P O K ih =>
    rcases h with ⟨h,b⟩
    change encode univ.toList (fun H => branch K b
      (permute (O.perm H) (state P init h H))) D = 0
    rw [encode_map, after_query_zero O _ (ih h) D hD, map_zero]

private theorem weighted_cell (x : X) (v : Database X Y → Wave Q)
    (f : Database X Y → ℝ) (hf : ∀ D a, f (update D x a) = f D) :
    ∑ D, f D * ‖cell x v D‖^2 = ∑ D, f D * ‖v D‖^2 := by
  rw [sum_slices x, sum_slices x (fun D => f D * ‖v D‖^2)]
  refine sum_congr rfl fun R _ => ?_
  have he (a : Option Y) : f (put x R a) = f (put x R none) := by
    simpa only [update_put] using hf (put x R none) a
  simp only [he, cell_put, ← mul_sum]
  rw [← PiLp.norm_sq_eq_of_L2, norm_comp, PiLp.norm_sq_eq_of_L2]

private theorem weighted_cells (xs : List X) (v : Database X Y → Wave Q)
    (f : Database X Y → ℝ) (hf : ∀ x ∈ xs, ∀ D a, f (update D x a) = f D) :
    ∑ D, f D * ‖onCells xs v D‖^2 = ∑ D, f D * ‖v D‖^2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [onCells]
    rw [weighted_cell x _ f (hf x (by simp))]
    exact ih (fun j hj => hf j (by simp [hj]))

/-- Compression of the visible entries does not affect any statistic of
the hidden records. -/
theorem hidden_marginal (U : Finset X) (v : (X → Y) → Wave Q)
    (f : Database X Y → ℝ) (hf : ∀ x ∉ U, ∀ D a, f (update D x a) = f D) :
    ∑ D, f D * ‖encode univ.toList v D‖^2 = ∑ D, f D * ‖encode U.toList v D‖^2 := by
  have hp : (univ : Finset X).toList.Perm (Uᶜ.toList ++ U.toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_append'.mpr
      ⟨nodup_toList _, nodup_toList _, ?_⟩)).mpr
    · intro i; simp; tauto
    · intro i hi hi'
      exact (mem_compl.mp (mem_toList.mp hi)) (mem_toList.mp hi')
  have ha (xs ys : List X) (g : Database X Y → Wave Q) :
      onCells (xs ++ ys) g = onCells xs (onCells ys g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.cons_append, onCells, ih]
  rw [encode, onCells_perm hp, ha]
  exact weighted_cells _ _ f (fun i hi => hf i (mem_compl.mp (mem_toList.mp hi)))

open Sampling

abbrev Coins (X : Type) := (X → Bool) × (X → Bool)
abbrev Draw (X Y : Type) := Coins X × Database X Y

def mask (c : Coins X) : Finset X := univ.filter fun i => c.2 i
def coinWeight (ρ θ : ℝ) (c : Coins X) : ℝ := Sampling.weight θ c.1 * Sampling.weight ρ c.2
def nHidden (z : Draw X Y) : ℝ := recordCount (active z.2) z.1.2
def nSample (z : Draw X Y) : ℝ := recordCount (active z.2) (thin z.1.2 z.1.1)

variable (P : Circuit X Y Q B t) (init : B → Q → ℂ) {ρ θ ε m : ℝ}

def massAt (U : Finset X) (D : Database X Y) : ℝ :=
  (∑ h, ‖encode U.toList (state P init h) D‖^2) / Fintype.card (X → Y)

def drawWeight (ρ θ : ℝ) (z : Draw X Y) : ℝ :=
  coinWeight ρ θ z.1 * massAt P init (mask z.1) z.2

omit [Nonempty Y] in
theorem massAt_nonneg (U : Finset X) (D : Database X Y) :
    0 ≤ massAt P init U D := by unfold massAt; positivity

omit [Nonempty Y] in
theorem drawWeight_nonneg (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (z : Draw X Y) : 0 ≤ drawWeight P init ρ θ z :=
  mul_nonneg (mul_nonneg (weight_nonneg hθ hθ' _) (weight_nonneg hρ hρ' _))
    (massAt_nonneg P init _ _)

theorem massAt_sum (hi : ∑ b, mass (init b) ≤ 1) (U : Finset X) :
    ∑ D, massAt P init U D ≤ 1 := by
  unfold massAt
  rw [← sum_div, div_le_iff₀ (by positivity), one_mul, sum_comm]
  simp only [encode, oracle_marginal]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : X → Y, (1:ℝ) := by
      refine sum_le_sum fun H _ => ?_
      simpa only [state, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp, mass] using
        (P.run_mass_le init H).trans hi
    _ = _ := by simp

theorem massAt_marginal (U : Finset X) (f : Database X Y → ℝ)
    (hf : ∀ x ∉ U, ∀ D a, f (update D x a) = f D) :
    ∑ D, massAt P init U D * f D = ∑ D, massAt P init univ D * f D := by
  simp only [massAt, div_mul_eq_mul_div, ← sum_div, sum_mul,
    mul_comm (‖_‖ ^ 2) (f _)]
  rw [sum_comm, sum_comm (s := (univ : Finset (Database X Y)))]
  exact congrArg (· / (Fintype.card (X → Y) : ℝ)) (sum_congr rfl fun h _ =>
    (hidden_marginal U (state P init h) f hf).symm)

private theorem draw_sum (ρ θ : ℝ) (f : Draw X Y → ℝ)
    (hf : ∀ c x, x ∉ mask c → ∀ D a, f (c, update D x a) = f (c,D)) :
    (∑ z, drawWeight P init ρ θ z * f z) =
      ∑ D, massAt P init univ D * mean (fun U => mean (fun F => f ((U,F),D)) ρ) θ := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ c, coinWeight ρ θ c * ∑ D, massAt P init univ D * f (c,D) := by
      refine sum_congr rfl fun c _ => ?_
      rw [← massAt_marginal P init (mask c) (fun D => f (c,D)) (hf c)]
      simp only [drawWeight, mul_sum, mul_assoc]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      simp only [Fintype.sum_prod_type, coinWeight, mean, mul_sum]
      refine sum_congr rfl fun U _ => sum_congr rfl fun F _ => ?_
      ring

omit [Fintype Y] [Nonempty Y] in
private theorem count_update (M : X → Bool) (i : X) (hi : M i = false)
    (D : Database X Y) (a : Option Y) :
    recordCount (active (update D i a)) M = recordCount (active D) M := by
  unfold recordCount
  congr 1
  ext j
  by_cases hj : j = i <;> simp [active, hj, hi, update_of_ne]

private theorem draw_tail (hi : ∑ b, mass (init b) ≤ 1)
    (ρ θ : ℝ) (f : Draw X Y → ℝ)
    (hf : ∀ c x, x ∉ mask c → ∀ D a, f (c, update D x a) = f (c,D))
    (h : ∀ D, (active D).card ≤ t →
      ((T:ℝ)+1) * mean (fun U => mean (fun F => f ((U,F),D)) ρ) θ ≤ 8) :
    ((T:ℝ)+1) * (∑ z, drawWeight P init ρ θ z * f z) ≤ 8 := by
  rw [draw_sum P init ρ θ f hf, mul_sum]
  apply le_trans (b := ∑ D, massAt P init univ D * 8)
  · refine sum_le_sum fun D _ => ?_
    rw [mul_left_comm ((T:ℝ)+1) (massAt P init univ D)]
    by_cases hs : (active D).card ≤ t
    · exact mul_le_mul_of_nonneg_left (h D hs) (massAt_nonneg P init _ _)
    · have he (h : History B t) := prefix_support P init h D (lt_of_not_ge hs)
      simp [massAt, he]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by norm_num) (massAt_sum P init hi univ)

/-- Both binomial tails for a partially compressed prefix with at most
`T+1` queries. This statement has no hypothesis about record support. -/
theorem prefix_tails (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε) :
    ((T:ℝ)+1) * (∑ z, drawWeight P init ρ θ z * (if 8*m ≤ nHidden z then 1 else 0)) ≤ 8 ∧
    ((T:ℝ)+1) * (∑ z, drawWeight P init ρ θ z * (if 8*(ε*m) ≤ nSample z then 1 else 0)) ≤ 8 := by
  have hh (D : Database X Y) (hD : (active D).card ≤ t) :=
    record_tails (active D) (hD.trans ht) he he' hscale hm hρ hρ' hθ hθ'
  constructor
  · apply draw_tail P init hi
    · intro c i hi D a
      have hif : c.2 i = false := by simpa [mask] using hi
      simp only [nHidden, count_update _ _ hif]
      rfl
    · intro D hD
      change ((T:ℝ)+1) * mean (fun _U : X → Bool => mean (fun F =>
        if 8*m ≤ (recordCount (active D) F : ℝ) then 1 else 0) ρ) θ ≤ 8
      rw [mean, ← sum_mul, weight_sum, one_mul]
      exact (hh D hD).1
  · apply draw_tail P init hi
    · intro c i hi D a
      have hif : c.2 i = false := by simpa [mask] using hi
      have hthin : thin c.2 c.1 i = false := by simp [thin, hif]
      simp only [nSample, count_update _ _ hthin]
      rfl
    · exact fun D hD => (hh D hD).2

theorem hidden_support (ρ θ : ℝ) (z : Draw X Y)
    (hz : drawWeight P init ρ θ z ≠ 0) : nHidden z ≤ t := by
  let f (D : Database X Y) : ℝ := if t < recordCount (active D) z.1.2 then 1 else 0
  have hzero : ∑ D, massAt P init (mask z.1) D * f D = 0 := by
    rw [massAt_marginal P init (mask z.1) f]
    · refine sum_eq_zero fun D _ => ?_
      unfold f
      split
      · rename_i h
        have he (k : History B t) :=
          prefix_support P init k D (h.trans_le (recordCount_le ..))
        simp [massAt, he]
      · rw [mul_zero]
    · intro i hi D a
      have hif : z.1.2 i = false := by simpa [mask] using hi
      unfold f
      rw [count_update _ _ hif]
  have h := (sum_eq_zero_iff_of_nonneg (fun D _ => mul_nonneg
    (massAt_nonneg P init (mask z.1) D) (show 0 ≤ f D by unfold f; split <;> simp))).mp
    hzero z.2 (mem_univ _)
  unfold nHidden
  apply Nat.cast_le.mpr
  by_contra! ht
  rw [show f z.2 = 1 by exact ite_eq_left ht, mul_one] at h
  exact hz (by rw [drawWeight, h, mul_zero])

theorem prefix_exceptional_mass {Z : Type} [Fintype Z] [DecidableEq Z]
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε)
    (data : Draw X Y → Z) :
    ∑ z, drawWeight P init ρ θ z *
      (if 8*(ε*m) < nSample z ∨
        16*m < conditionalCount (drawWeight P init ρ θ) nHidden data (data z)
       then nHidden z else 0) ≤ 24 := by
  have hρ1 : ρ ≤ 1 :=
    hρ'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  obtain ⟨hd, ha⟩ := prefix_tails P init hi ht he he' hscale hm hρ hρ' hθ hθ'
  exact exceptional_mass _ _ _ _ (drawWeight_nonneg P init hρ hρ1 hθ (by linarith))
    (by rw [hm]; positivity) (by intro z; unfold nHidden; positivity)
    (fun z hz => (hidden_support P init ρ θ z hz).trans (by exact_mod_cast ht)) hd ha

end
end Collision.CubeRoot.Records
