module

public import Collision.CubeRootPhase
import Mathlib.Tactic

/-! # Physical subtraction at one query

The coefficients of a linear combination of runs can be absorbed in the
prequery vectors. After subtracting the propagated difference and the
change of the reference query, a visible address contributes zero. At
a hidden address the discrepancy is exactly twice the difference of
the amplitudes carrying the opposite tag.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
noncomputable section

variable {X Y Q I J : Type} [Fintype I] [Fintype J]
  (O : Query X Y Q) (G G' : X → Y) (H : I → X → Y) (H' : J → X → Y)
  (v : I → Q → ℂ) (v' : J → Q → ℂ)

/-- Output discrepancy of a sum of runs relative to one table. -/
def slotDefect : Q → ℂ :=
  (∑ a, shiftAt O (H a) (v a)) - shiftAt O G (∑ a, v a)

/-- Error after subtracting the propagated difference and the effect
of replacing G by G' on the first input. -/
def stepError : Q → ℂ :=
  (∑ a, shiftAt O (H' a) (v' a)) - (∑ a, shiftAt O (H a) (v a)) -
    shiftAt O G' ((∑ a, v' a) - ∑ a, v a) -
    (shiftAt O G' (∑ a, v a) - shiftAt O G (∑ a, v a))

theorem stepError_sub :
    stepError O G G' H H' v v' = slotDefect O G' H' v' - slotDefect O G H v := by
  funext q
  simp only [stepError, slotDefect, shiftAt, Pi.sub_apply]
  abel

namespace PhaseBasis

variable {O} [Fintype Q] [DecidableEq Y] {m : ℕ} (P : PhaseBasis O m)

/-- The sign-tagged prequery vector summed over hidden tables. -/
def sumTag (H : I → X → Y) (v : I → Q → ℂ) : Q → Option Bool → ℂ :=
  ∑ a, P.tag (H a) (v a)

theorem sumTag_apply (H : I → X → Y) (v : I → Q → ℂ) (q : Q) (y : Option Bool) :
    P.sumTag H v q y = ∑ a, if ((O.address q).map (H a)).map (P.sign q) = y then
      P.encode (v a) q else 0 := by
  simp only [sumTag, Finset.sum_apply, tag, label]
  rfl

theorem read_sumTag (H : I → X → Y) (v : I → Q → ℂ) :
    tagSum (P.sumTag H v) = P.encode (∑ a, v a) ∧
    tagDiff (P.sumTag H v) = P.encode (∑ a, shiftAt O (H a) (v a)) := by
  simpa only [sumTag, one_smul] using P.read_combination (fun _ => 1) H v

theorem encode_slotDefect_zero (G : X → Y) (H : I → X → Y) (v : I → Q → ℂ) (q : Q)
    (h : ∀ a, P.label (H a) q = P.label G q) :
    P.encode (slotDefect O G H v) q = 0 := by
  rw [slotDefect, map_sub, Pi.sub_apply, sub_eq_zero, P.diagonal, map_sum, map_sum,
    Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [P.diagonal]
  unfold label sign at h
  rw [h a]

theorem encode_slotDefect_active (G : X → Y) (H : I → X → Y) (v : I → Q → ℂ)
    (q : Q) {i : X} (hi : O.address q = some i) :
    P.encode (slotDefect O G H v) q =
      -2 * (if P.sign q (G i) then -1 else 1 : ℂ) *
        P.sumTag H v q (some (!(P.sign q (G i)))) := by
  have h : P.sumTag H v q none = 0 := by simp [sumTag_apply, hi]
  rw [slotDefect, map_sub, Pi.sub_apply, ← (P.read_sumTag H v).2, P.diagonal,
    ← (P.read_sumTag H v).1]
  simpa only [hi, sign, Option.map_some, Option.some.injEq] using!
    tagDiff_wrong (P.sumTag H v) q (P.sign q (G i)) h

variable (D : X → Bool) (h : ∀ a i, D i = false → H a i = G i)
    (h' : ∀ a i, D i = false → H' a i = G' i)
    (hg : ∀ i, D i = true → G i = G' i)

include h h' hg

theorem stepError_sq (q : Q) :
    ‖P.encode (stepError O G G' H H' v v') q‖^2 =
      (O.address q).elim 0 (fun i => if D i then
        4 * ‖P.sumTag H' v' q (some (!(P.sign q (G i)))) -
          P.sumTag H v q (some (!(P.sign q (G i))))‖^2 else 0) := by
  rw [stepError_sub, map_sub, Pi.sub_apply]
  cases hi : O.address q with
  | none =>
    rw [P.encode_slotDefect_zero G' H' v' q (by simp [label, hi]),
      P.encode_slotDefect_zero G H v q (by simp [label, hi])]
    simp
  | some i =>
    cases hd : D i with
    | false =>
      rw [P.encode_slotDefect_zero G' H' v' q (by intro a; simp [label, hi, h' a i hd]),
        P.encode_slotDefect_zero G H v q (by intro a; simp [label, hi, h a i hd])]
      simp [hd]
    | true =>
      rw [P.encode_slotDefect_active G' H' v' q hi, P.encode_slotDefect_active G H v q hi,
        ← hg i hd, ← mul_sub, norm_mul, norm_mul]
      cases hs : P.sign q (G i) <;> simp [hs, hd] <;> ring

theorem stepError_mass :
    mass (stepError O G G' H H' v v') =
      ∑ q, (O.address q).elim 0 (fun i => if D i then
        4 * ‖P.sumTag H' v' q (some (!(P.sign q (G i)))) -
          P.sumTag H v q (some (!(P.sign q (G i))))‖^2 else 0) := by
  rw [← P.iso, mass]
  exact sum_congr rfl fun q _ => P.stepError_sq G G' H H' v v' D h h' hg q

end PhaseBasis
end
end Collision.CubeRoot
