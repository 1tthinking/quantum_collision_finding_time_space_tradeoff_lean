module

public import Collision.HiddenDatabase
public import Collision.PartialCompression
public import Collision.TracePotential
import Mathlib.Tactic

/-! A diagonal log-trace potential on the whole hidden database. Its change on a
query is computed on the actual compressed cell, one outside database at a time. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Matrix Finset QueryBound PartialCompression
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} [Nonempty (Fin d)]

/-- A memory effect for each recorded label in the hidden database, as in (5.7). -/
noncomputable def weight (U : Finset X) (F : X → Y → Matrix (Fin d) (Fin d) ℂ)
    (D : Database X Y) : Matrix (Fin d) (Fin d) ℂ := ∑ x ∈ U, (D x).elim 0 (F x)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Nonempty (Fin d)] in
theorem weight_nonneg (U : Finset X) (F : X → Y → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ x y, 0 ≤ F x y) (D : Database X Y) : 0 ≤ weight U F D :=
  sum_nonneg fun x _ => by cases D x with | none => exact le_rfl | some y => exact h x y

omit [Fintype X] [Fintype Y] [Nonempty Y] [Nonempty (Fin d)] in
/-- On a hidden cell the change of the matrix weight is exactly the new effect. -/
theorem weight_put {U : Finset X} (F : X → Y → Matrix (Fin d) (Fin d) ℂ)
    {x : X} (hx : x ∈ U) (R : Outside X Y x) (y : Y) :
    weight U F (put x R (some y)) = weight U F (put x R none) + F x y := by
  classical
  unfold weight
  rw [← Finset.sum_erase_add _ _ hx, ← Finset.sum_erase_add _ _ hx]
  simp only [put_self, Option.elim_some, Option.elim_none, add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjx := (mem_erase.mp hj).1
  simp [put, Equiv.funSplitAt, Equiv.piSplitAt, hjx]

/-- The scalar potential of a database amplitude array. -/
noncomputable def expectedPotential (W : Database X Y → Matrix (Fin d) (Fin d) ℂ)
    (v : Database X Y → E) : ℝ := ∑ D, matrixPotential (W D) * ‖v D‖ ^ 2

omit [Nonempty Y] [InnerProductSpace ℝ E] in
private theorem cellPotential (W : Matrix (Fin d) (Fin d) ℂ) (hW : W.IsHermitian)
    (F : Y → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ y, (F y).IsHermitian) (v : Cell Y E) :
    (∑ a : Option Y, matrixPotential (W + a.elim 0 F) * ‖v a‖ ^ 2) =
      matrixPotential W * ‖v‖ ^ 2 + potential (fun y => logTraceIncrement W (F y)) v := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Option.elim_none, Option.elim_some,
    add_zero, potential, increment_eq_sub W _ hW (hF _)]
  simp only [mul_add, sub_mul, sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The fixed-address compressed oracle on a whole database. -/
noncomputable def queryAt (x : X) (V : Option Y → E → E) (v : Database X Y → E)
    (D : Database X Y) := query V (WithLp.toLp 2 fun a => v (Function.update D x a)) (D x)

omit [Fintype X] [Nonempty Y] in
private theorem queryAt_put (x : X) (V : Option Y → E → E) (v : Database X Y → E)
    (R : Outside X Y x) (a : Option Y) :
    queryAt x V v (put x R a) = query V (WithLp.toLp 2 fun a => v (put x R a)) a := by
  simp [queryAt, update_put]

/-- A hidden-address query costs `16√((e−1)u)` times its input mass. `W` may
depend on all other cells, and both the old weight and the new effect can vary
with the entire outside database. -/
theorem databaseQueryDrift (x : X) (W : Database X Y → Matrix (Fin d) (Fin d) ℂ)
    (F : Outside X Y x → Y → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ D, 0 ≤ W D)
    (adds : ∀ R y, W (put x R (some y)) = W (put x R none) + F R y)
    (h₀ : ∀ R y, 0 ≤ F R y) (h₁ : ∀ R y, F R y ≤ 1) (u : ℝ) (hu : 0 ≤ u)
    (avg : ∀ R, ∑ y, F R y ≤ (Fintype.card Y * u : ℝ) • 1)
    (V : Option Y → E → E) (hV : ∀ a v, ‖V a v‖ = ‖v‖) (v : Database X Y → E) :
    expectedPotential W (queryAt x V v) ≤ expectedPotential W v +
      16 * Real.sqrt ((Real.exp 1 - 1) * u) * ∑ D, ‖v D‖ ^ 2 := by
  let c := 16 * Real.sqrt ((Real.exp 1 - 1) * u)
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have slice (R : Outside X Y x) :
      ∑ a, matrixPotential (W (put x R a)) * ‖queryAt x V v (put x R a)‖ ^ 2 ≤
        (∑ a, matrixPotential (W (put x R a)) * ‖v (put x R a)‖ ^ 2) + c * ∑ a, ‖v (put x R a)‖ ^ 2 := by
    let g : Cell Y E := WithLp.toLp 2 fun a => v (put x R a)
    let B := W (put x R none)
    have hB := (IsSelfAdjoint.of_nonneg (hW (put x R none))).isHermitian
    have hF y := (IsSelfAdjoint.of_nonneg (h₀ R y)).isHermitian
    have hcell (a : Option Y) : W (put x R a) = B + a.elim 0 (F R) := by cases a <;> simp [B, adds]
    have hnorm : ‖query V g‖ = ‖g‖ := by
      rw [query, norm_comp]
      calc ‖controlled V (comp g)‖ = ‖comp g‖ := by simp only [PiLp.norm_eq_of_L2, controlled, hV]
           _ = ‖g‖ := norm_comp _
    simp_rw [queryAt_put, hcell]
    change (∑ a, matrixPotential (B + a.elim 0 (F R)) * ‖query V g a‖ ^ 2) ≤
      (∑ a, matrixPotential (B + a.elim 0 (F R)) * ‖g a‖ ^ 2) + c * ∑ a, ‖g a‖ ^ 2
    rw [cellPotential B hB _ hF, cellPotential B hB _ hF, hnorm, ← PiLp.norm_sq_eq_of_L2]
    have hd := queryDrift (fun y => logTraceIncrement B (F R y)) (mul_nonneg he hu)
      (fun y => logTraceIncrement_nonneg _ _ hB (h₀ R y))
      (effectIncrementMoment B hB _ (h₀ R) (h₁ R) u (avg R)) V hV g
    linarith
  unfold expectedPotential
  rw [sum_slices x, sum_slices x (fun D => matrixPotential (W D) * ‖v D‖ ^ 2),
    sum_slices x (fun D => ‖v D‖ ^ 2), Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun R _ => slice R

end Collision.HiddenDatabase
