module

public import Collision.CubeRootRunComparison
public import Collision.CubeRootPhysicalColumns
import Mathlib.Tactic

/-! # Reading columns as combinations of trajectories

The inverse of the table amplitude weight is used only on the physical
work rows and on actual prefix histories. The failure row does not enter
the decoded run. The same coefficients are used at all interval cuts.
-/

@[expose] public section
namespace Collision
open Matrix Finset Function Real
open scoped BigOperators Classical
noncomputable section

namespace Circuit
variable {X Y Q B : Type} [Fintype Q] [Fintype B] {b : ℕ}

theorem segment_scalar (D : Circuit X Y Q B b) (c : ℂ) (v : Q → ℂ)
    (G : X → Y) (u : Outcomes B b) :
    D.runSegment (c • v) G u = c • D.runSegment v G u := by
  induction D with
  | start => rfl
  | step D O K ih =>
    rcases u with ⟨u,k⟩
    rw [runSegment, runSegment, ← map_smul]
    simp only [ih, Pi.smul_apply]
    rfl

theorem trajectory_scalar [DecidableEq Y] (D : Circuit X Y Q B b) (c : ℂ)
    (v : Q → ℂ) (G : X → Y) :
    D.trajectory (c • v) G = c • D.trajectory v G := by
  have ht : D.tape (c • v) G = c • D.tape v G := by
    induction D with
    | start => rfl
    | step D O K ih =>
      funext j
      rcases j with j|⟨u,q,y⟩
      · exact congrFun ih j
      · change (if (O.address q).map G = y then D.runSegment (c • v) G u q else 0) =
          c • (if (O.address q).map G = y then D.runSegment v G u q else 0)
        rw [segment_scalar, Pi.smul_apply]
        split <;> simp
  funext j
  rcases j with j|⟨u,q⟩
  · exact congrFun ht j
  · exact congrFun (D.segment_scalar c v G u) q
end Circuit

namespace CubeRoot.Physical
open Circuit
variable {N d k b t : ℕ}

abbrev Hist (k t : ℕ) := History (Fin k) t
abbrev Index (N k t : ℕ) := Table N × Hist k t
abbrev Message (N d k t b : ℕ) := Matrix (Row d k b) (PhysicalCol N k t) ℂ
abbrev Multiplier (N k t : ℕ) := Matrix (PhysicalCol N k t) (PhysicalCol N k t) ℂ
abbrev Block (N d k b : ℕ) := Circuit (Fin N) (Fin N) (Fin d) (Fin k) b

def joinTable (m : Fin N → Bool) (G H : Table N) : Table N :=
  fun i => if m i then H i else G i

def col (A : Message N d k t b) (H : Table N) (h : Hist k t) (r : WorkRow d k b) : ℂ :=
  √(Fintype.card (Table N):ℝ) • A (some r) (H, some h)

theorem col_sub (A B : Message N d k t b) (H : Table N) (h : Hist k t) :
    col (A - B) H h = col A H h - col B H h := by
  funext r
  simp [col, smul_sub]

theorem col_mean (A : Message N d k t b) :
    (𝔼 H, ∑ h, mass (col A H h)) ≤ hs A := by
  let : Nonempty (Table N) := ⟨id⟩
  have hn : (Fintype.card (Table N):ℝ) ≠ 0 := by positivity
  have he : (𝔼 H, ∑ h, mass (col A H h)) =
      ∑ r, ∑ H, ∑ h, ‖A (some r) (H,some h)‖^2 := by
    simp only [Fintype.expect_eq_sum_div_card, mass, col, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ hn]
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := (univ : Finset (Table N × Hist k t))) (t := (univ :
        Finset (WorkRow d k b))) (f := fun a r => ‖A (some r) (a.1,some a.2)‖^2))
  rw [he, hs, Fintype.sum_option]
  apply le_add_of_nonneg_of_le (Resolvent.mass_nonneg _) _
  refine sum_le_sum fun r _ => ?_
  rw [mass, Fintype.sum_prod_type]
  refine sum_le_sum fun H _ => ?_
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
  (P : IntervalBasis D) (m : Fin N → Bool) (G H : Table N) (h : Hist k t)

/-- Read a product on the right. The auxiliary history column in each
failure block is zero on all ordinary work rows. -/
def combination (B : Multiplier N k t) : Runs (Fin N) (Fin N) (Fin d) (Index N k t) :=
  { hidden := Prod.fst
    v := fun a => B (a.1, some a.2) (H,some h) • L.run init (joinTable m G a.1) a.2 }

def tagged {α : Type} [Fintype α] (u : Runs (Fin N) (Fin N) (Fin d) α) :=
  ∑ a, phaseRows D P (D.trajectory (u.v a) (u.oracle m G a))

theorem tagged_combination (B : Multiplier N k t) :
    tagged D P m G (combination L init m G H h B) =
      col (physicalColumns L D init P m G * B) H h := by
  let : Nonempty (Table N) := ⟨id⟩
  have hn : √(Fintype.card (Table N):ℝ) ≠ 0 := by positivity
  funext r
  simp only [tagged, combination, trajectory_scalar, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, col, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_option,
    physicalColumns_some_none, zero_mul, zero_add, physicalColumns_some, Finset.smul_sum]
  refine sum_congr rfl fun J _ => sum_congr rfl fun a _ => ?_
  change _ * trajectoryColumns L D init P (joinTable m G J) r a = _
  rw [← smul_mul_assoc, smul_inv_smul₀ hn, mul_comm]
  rfl

/-- A centered table entry is one physical column minus the average
of all of its label replacements. -/
def labelTable (i y : Fin N) (a : Option (Fin N)) : Table N :=
  update G i (a.getD y)

def labelCoeff (a : Option (Fin N)) : ℂ :=
  if a.isSome then -(N : ℂ)⁻¹ else 1

def labelInput (i y : Fin N) (a : Option (Fin N)) : Fin d → ℂ :=
  labelCoeff a • L.run init (labelTable G i y a) h

theorem record_cut (i y : Fin N) (u : Outcomes (Fin k) b) :
    L.recordInput init b D G y i (h,u) =
      ∑ a, D.runSegment (labelInput L init G h i y a) (labelTable G i y a) u := by
  funext q
  simp only [recordInput, centerVec, Pi.sub_apply, expect_apply, Fintype.expect_eq_sum_div_card,
    labelInput, segment_scalar, Finset.sum_apply, Pi.smul_apply, Fintype.sum_option,
    labelCoeff, labelTable, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
    ↓reduceIte, Option.getD_none, Option.getD_some, update_idem, smul_eq_mul, one_mul,
    ← Finset.mul_sum, Fintype.card_fin]
  ring

def recordRows (i y : Fin N) :=
  ∑ a, phaseRows D P (D.trajectory (labelInput L init G h i y a) (labelTable G i y a))

/-- This matrix keeps only the physical rows. The old address is hidden
and the common label is supplied by the draw. -/
def target (z : Draw N) (i : Fin N) : Message N d k t b :=
  Matrix.of fun r a => match r, a.2 with
  | some j, some o => if z.1 i then (√(Fintype.card (Table N):ℝ))⁻¹ •
      recordRows L D init P (joinTable z.1 z.2.1 a.1) o i z.2.2 j else 0
  | _, _ => 0

theorem col_target (z : Draw N) (i : Fin N) (hi : z.1 i = true) :
    col (target L D init P z i) H h =
      recordRows L D init P (joinTable z.1 z.2.1 H) h i z.2.2 := by
  let : Nonempty (Table N) := ⟨id⟩
  have hn : √(Fintype.card (Table N):ℝ) ≠ 0 := by positivity
  funext r
  simp only [col, target, Matrix.of_apply, hi, ↓reduceIte, smul_inv_smul₀ hn]

end CubeRoot.Physical
end
end Collision
