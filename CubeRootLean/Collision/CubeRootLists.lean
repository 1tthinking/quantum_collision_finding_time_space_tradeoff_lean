module

public import Collision.CubeRootClip
public import Collision.HiddenBound
import Mathlib.Tactic

/-! # Counting hits among lists of proposed labels

The diagonal entries of an effect index the proposed lists. Its diagonal
sum over hidden records counts the hits of each list. Thus the operator
norm dominates the best list, even if it is chosen after reading all the
records. This is the estimate (lists) in `Kewen/right.tex`.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Matrix HiddenDatabase PartialCompression
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator Classical
noncomputable section

variable {X Y Q B Ω : Type} {d t : ℕ}

/-- Number of nonblank hits of one list. -/
def listHits (U : Finset X) (D : Database X Y) (L : X → Finset Y) : ℝ :=
  ∑ x ∈ U, (D x).elim 0 (fun y => if y ∈ L x then 1 else 0)

private def listEffect (L : Fin d → X → Finset Y) (x : X) (y : Y) :
    Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun a => if y ∈ L a x then 1 else 0

private theorem listEffect_nonneg (L : Fin d → X → Finset Y) (x : X) (y : Y) :
    0 ≤ listEffect L x y := by
  rw [nonneg_iff_posSemidef, listEffect, posSemidef_diagonal_iff]
  intro a
  split <;> simp

private theorem listEffect_le (L : Fin d → X → Finset Y) (x : X) (y : Y) :
    listEffect L x y ≤ 1 := by
  rw [Matrix.le_iff, listEffect, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro a
  split <;> simp

private theorem listEffect_sum [Fintype Y] (L : Fin d → X → Finset Y) (x : X)
    (u : ℝ) (h : ∀ a, ((L a x).card : ℝ) ≤ Fintype.card Y * u) :
    ∑ y, listEffect L x y ≤ (Fintype.card Y * u : ℝ) • 1 := by
  have he : (Fintype.card Y * u : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (∑ y, listEffect L x y) =
      diagonal (fun a => ((Fintype.card Y * u - (L a x).card : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, listEffect, Complex.real_smul]
    · simp [Matrix.sum_apply, listEffect, hab, diagonal_apply_ne]
  rw [Matrix.le_iff, he, posSemidef_diagonal_iff]
  intro a
  exact_mod_cast (sub_nonneg.mpr (h a))

variable [Nonempty (Fin d)]

/-- Count for the most successful list on the realized database. -/
def bestListHits (U : Finset X) (D : Database X Y) (L : Fin d → X → Finset Y) : ℝ :=
  univ.sup' univ_nonempty (fun a => listHits U D (L a))

theorem listHits_le (U : Finset X) (D : Database X Y) (L : Fin d → X → Finset Y)
    (a : Fin d) : listHits U D (L a) ≤ bestListHits U D L :=
  le_sup' (fun b => listHits U D (L b)) (mem_univ a)

private theorem bestListHits_le_norm (U : Finset X) (D : Database X Y)
    (L : Fin d → X → Finset Y) :
    bestListHits U D L ≤ ‖weight U (listEffect L) D‖ := by
  have he : weight U (listEffect L) D =
      diagonal (fun a => (listHits U D (L a) : ℂ)) := by
    ext a b
    rw [weight, Matrix.sum_apply, diagonal_apply, listHits, Complex.ofReal_sum]
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left (rfl : a = a)]
      refine sum_congr rfl fun x _ => ?_
      cases D x <;> simp [listEffect, apply_ite]
    · rw [ite_eq_right hab]
      refine sum_eq_zero fun x _ => ?_
      cases D x <;> simp [listEffect, diagonal_apply_ne _ hab]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply Finset.sup'_le
  intro a _
  apply le_trans _ (norm_le_pi_norm (fun a => (listHits U D (L a) : ℂ)) a)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [Fintype Ω]

/-- The list observer can use all visible entries and any randomness
independent of the executed circuit. Only the mask marginals are needed.
The total mass is normalized by the number of ordinary oracle tables. -/
theorem lists_bound (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (U : Ω → Finset X) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then p ω else 0) = ρ)
    (L : Ω → Database X Y → Fin d → X → Finset Y)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, L ω (Function.update D x a) = L ω D)
    (α : ℝ) (hα : 0 ≤ α)
    (density : ∀ ω D a x, ((L ω D a x).card : ℝ) ≤ Fintype.card Y * α) :
    (∑ ω, p ω * ∑ h, ∑ D,
      bestListHits (U ω) D (L ω D) * ‖encode (U ω).toList (state P init h) D‖ ^ 2) /
      Fintype.card (X → Y) ≤
      log d + (t : ℝ) * (16 * √((exp 1 - 1) * α) * ρ) := by
  have hM : 0 < (Fintype.card (X → Y) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 1 ≤ (d : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by simpa using Fintype.card_pos (α := Fin d))
  have hb := hiddenPrefixBound P init p hp hp1 U ρ hρ marginal
    (fun ω D => listEffect (L ω D))
    (fun ω D x hx a => by rw [locality ω D x hx a])
    (fun _ _ => listEffect_nonneg _) (fun _ _ => listEffect_le _) α hα
    (fun ω D x => listEffect_sum _ x α (fun a => density ω D a x))
  rw [div_le_iff₀ hM, mul_comm _ (Fintype.card (X → Y) : ℝ)]
  refine le_trans ?_ (hb.trans ?_)
  · refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
    exact sum_le_sum fun h _ => sum_le_sum fun D _ =>
      mul_le_mul_of_nonneg_right (bestListHits_le_norm _ _ _) (sq_nonneg _)
  · have hl := log_nonneg hd
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le hi) (by positivity)

section Strings
variable {s : ℕ}

/-- The observed sample padded with blanks at every unobserved address. -/
abbrev SparseString (X Y : Type) [Fintype X] (s : ℕ) :=
  {z : Database X Y // (univ.filter (fun x => z x ≠ none)).card ≤ s}

instance sparseString_nonempty : Nonempty (SparseString X Y s) :=
  ⟨⟨fun _ => none, by simp⟩⟩

omit [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem exists_sparse_code (z : SparseString X Y s) :
    ∃ w : Fin s → Option (X × Y), ∀ x y, z.val x = some y ↔ ∃ i, w i = some (x,y) := by
  let S := univ.filter (fun x => z.val x ≠ none)
  obtain ⟨e⟩ : Nonempty (S ↪ Fin s) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,
      Fintype.card_fin] using z.property)
  let f (i : S) := (z.val i).map fun y => (i.val, y)
  refine ⟨Function.extend e f (fun _ => none), fun x y => ⟨fun h => ?_, ?_⟩⟩
  · have hx : x ∈ S := by simp [S, h]
    refine ⟨e ⟨x,hx⟩, ?_⟩
    rw [e.injective.extend_apply]
    simp [f, h]
  · rintro ⟨i, hi⟩
    by_cases he : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := he
      rw [e.injective.extend_apply] at hi
      unfold f at hi
      cases ha : z.val a with
      | none => simp [ha] at hi
      | some b =>
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2, ha]
    · rw [Function.extend_apply' _ _ _ he] at hi
      contradiction

omit [DecidableEq X] [Nonempty Y] in
/-- Each nonblank requires one address-label pair, and unused slots
are padded. This also handles an empty sample. -/
theorem sparseString_card_le (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] (s : ℕ) :
    Fintype.card (SparseString X Y s) ≤ (Fintype.card X * Fintype.card Y + 1)^s := by
  choose code ok using (exists_sparse_code (X := X) (Y := Y) (s := s))
  have hi : Function.Injective code := by
    intro z w he
    apply Subtype.ext
    funext x
    have eq (y : Y) : z.val x = some y ↔ w.val x = some y := by rw [ok, ok, he]
    cases hz : z.val x with
    | none =>
      cases hw : w.val x with
      | none => rfl
      | some y => exact hz.symm.trans ((eq y).mpr hw)
    | some y => exact ((eq y).mp hz).symm
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    using Fintype.card_le_of_injective code hi

omit [DecidableEq X] [Nonempty Y] in
theorem sparseString_log_le (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] (s : ℕ) :
    log (Fintype.card (SparseString X Y s)) ≤
      s * log (Fintype.card X * (Fintype.card Y : ℝ) + 1) := by
  have h := Real.log_le_log
    (show 0 < (Fintype.card (SparseString X Y s) : ℝ) by exact_mod_cast Fintype.card_pos)
    (Nat.cast_le (α := ℝ) |>.mpr (sparseString_card_le X Y s))
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, log_pow] using h

set_option maxHeartbeats 900000 in
/-- The list for the realized retained string can be selected using the
whole compressed database. Each proposed conditional probability table
must be computable without inspecting any hidden entry. For unretained or
impossible strings one may use a zero table. -/
theorem clipped_lists_bound (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (U : Ω → Finset X) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (marginal : ∀ x, (∑ ω, if x ∈ U ω then w ω else 0) = ρ)
    (p : Ω → Database X Y → SparseString X Y s → X → Y → ℝ)
    (locality : ∀ ω D x, x ∈ U ω → ∀ a, p ω (Function.update D x a) = p ω D)
    {K m : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hp : ∀ ω D z i y, 0 ≤ p ω D z i y)
    (hrow : ∀ ω D z i, ∑ y, p ω D z i y ≤ 1)
    (htotal : ∀ ω D z, ∑ i, ∑ y, p ω D z i y ≤ 16 * m)
    (observed : Ω → Database X Y → SparseString X Y s) :
    (∑ ω, w ω * ∑ h, ∑ D,
      listHits (U ω) D (badLabels K m (p ω D (observed ω D))) *
        ‖encode (U ω).toList (state P init h) D‖ ^ 2) / Fintype.card (X → Y) ≤
      s * log (Fintype.card X * (Fintype.card Y : ℝ) + 1) +
        (t : ℝ) * (16 * √((exp 1 - 1) * (17 / K)) * ρ) := by
  let e := Fintype.equivFin (SparseString X Y s)
  let L := fun ω D a => badLabels K m (p ω D (e.symm a))
  have : Nonempty (Fin (Fintype.card (SparseString X Y s))) :=
    ⟨e (Classical.arbitrary _)⟩
  have hb := lists_bound P init hi w hw hw1 U ρ hρ marginal L
    (fun ω D x hx a => by simp only [L, locality ω D x hx a])
    (17 / K) (by positivity) (fun ω D a =>
      badLabels_card_le hK hm (hp ω D (e.symm a)) (hrow ω D (e.symm a)) (htotal ω D (e.symm a)))
  refine le_trans ?_ (hb.trans (add_le_add_left (sparseString_log_le X Y s) _))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
  refine sum_le_sum fun h _ => sum_le_sum fun D _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [L, Equiv.symm_apply_apply] using
    listHits_le (U ω) D (L ω D) (e (observed ω D))

end Strings

end
end Collision.CubeRoot
