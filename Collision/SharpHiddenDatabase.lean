module

public import Collision.SharpHiddenMoment
import Mathlib.Tactic

/-! # Sharp drift across the hidden database with revealed-data-dependent tests -/

@[expose] public section
namespace Collision.HiddenDatabase

open Function Matrix Finset PartialCompression QueryBound
open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators Classical
noncomputable section

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} [Nonempty (Fin d)]

omit [Nonempty Y] [InnerProductSpace ℝ E] in
private theorem slicePotential (W : Matrix (Fin d) (Fin d) ℂ) (hW : W.IsHermitian)
    (F : Y → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ y, (F y).IsHermitian) (v : Cell Y E) :
    (∑ a : Option Y, matrixPotential (W + a.elim 0 F) * ‖v a‖ ^ 2) =
      matrixPotential W * ‖v‖ ^ 2 + potential (fun y => logTraceIncrement W (F y)) v := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Option.elim_none, Option.elim_some,
    add_zero, potential, increment_eq_sub W _ hW (hF _)]
  simp only [mul_add, sub_mul, sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [Fintype X] [Nonempty Y] in
private theorem sliceQuery (x : X) (V : Option Y → E → E) (v : Database X Y → E)
    (R : Outside X Y x) (a : Option Y) :
    queryAt x V v (put x R a) = query V (WithLp.toLp 2 fun a => v (put x R a)) a := by
  simp [queryAt, update_put]


omit [Fintype X] in
private theorem physicalSlice (x : X) (U : Finset X) (hx : x ∈ U)
    (f : (X → Y) → E) (R : Outside X Y x) :
    comp (WithLp.toLp 2 fun a => encode U.toList f (put x R a)) none = 0 := by
  rw [← cell_put]
  rw [encode, onCells_perm (List.perm_cons_erase (U.mem_toList.mpr hx)), onCells, cell_twice]
  apply onCells_zero_fibre _ x (List.Nodup.not_mem_erase U.nodup_toList) none _ _ _ (put_self ..)
  intro D hD
  have h : D ∉ Set.range (labelEmbedding X Y) := by
    rintro ⟨H,rfl⟩
    simp [labelEmbedding] at hD
  exact extend_apply' _ _ _ h

/-- A weight depending only on the revealed cells can be moved through compression. -/
theorem weightedOracleMarginal (xs : List X) (ε : Database X Y → ℝ)
    (hε : ∀ D x, x ∈ xs → ∀ a, ε (update D x a) = ε D)
    (f : (X → Y) → E) :
    ∑ D, ε D * ‖encode xs f D‖ ^ 2 = ∑ H, ε (labelEmbedding X Y H) * ‖f H‖ ^ 2 := by
  induction xs with
  | nil =>
    let e := labelEmbedding X Y
    have h (D : Database X Y) : ε D * ‖ordinary f D‖ ^ 2 =
        extend e (fun H => ε (e H) * ‖f H‖ ^ 2) 0 D := by
      by_cases hD : D ∈ Set.range e
      · obtain ⟨H,rfl⟩ := hD
        simp [ordinary, e.injective.extend_apply, e]
      · simp [ordinary, e, extend_apply' _ _ _ hD]
    simp only [encode, onCells, h]
    exact Finset.sum_extend_zero_of_injective _ e.injective (fun _ => mem_univ _)
  | cons x xs ih =>
    rw [← ih (fun D j hj => hε D j (List.mem_cons_of_mem x hj))]
    rw [sum_slices x, sum_slices x (fun D => ε D * ‖encode xs f D‖ ^ 2)]
    refine sum_congr rfl fun R _ => ?_
    have he (a : Option Y) : ε (put x R a) = ε (put x R none) := by
      simpa only [update_put] using hε (put x R none) x (List.mem_cons_self ..) a
    simp only [he, ← Finset.mul_sum, encode, onCells, cell_put]
    let v : Cell Y E := WithLp.toLp 2 fun a => encode xs f (put x R a)
    change _ * (∑ a, ‖comp v a‖ ^ 2) = _ * (∑ a, ‖v a‖ ^ 2)
    rw [← PiLp.norm_sq_eq_of_L2, norm_comp, PiLp.norm_sq_eq_of_L2]

/-- The cost of a query at a fixed hidden address can retain the exact
second-moment parameter for each revealed oracle. -/
theorem sharpDatabaseDrift (x : X) (U : Finset X) (hx : x ∈ U)
    (W : Database X Y → Matrix (Fin d) (Fin d) ℂ)
    (F : Outside X Y x → Y → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ D, 0 ≤ W D)
    {β : ℝ} (hb : 0 < β)
    (adds : ∀ R y, W (put x R (some y)) = W (put x R none) + β • F R y)
    (h₀ : ∀ R y, 0 ≤ F R y) (h₁ : ∀ R y, F R y ≤ 1)
    (ε : Database X Y → ℝ) (he : ∀ D, 0 ≤ ε D)
    (hε : ∀ D j, j ∈ U → ∀ a, ε (update D j a) = ε D)
    (avg : ∀ R, TestMoment (F R) (ε (put x R none)))
    (V : Option Y → E → E) (hV : ∀ a v, ‖V a v‖ = ‖v‖) (f : (X → Y) → E) :
    expectedPotential W (queryAt x V (encode U.toList f)) ≤
      expectedPotential W (encode U.toList f) +
      2 * (Real.exp β - 1) * ∑ H, ε (labelEmbedding X Y H) * ‖f H‖ ^ 2 := by
  rw [← weightedOracleMarginal U.toList ε (fun D j hj => hε D j (U.mem_toList.mp hj)) f]
  let c := 2 * (Real.exp β - 1)
  let v := encode U.toList f
  have hæ : 0 ≤ Real.exp β - 1 := sub_nonneg.mpr (Real.one_le_exp hb.le)
  have slice (R : Outside X Y x) :
      ∑ a, matrixPotential (W (put x R a)) * ‖queryAt x V v (put x R a)‖ ^ 2 ≤
      (∑ a, matrixPotential (W (put x R a)) * ‖v (put x R a)‖ ^ 2) +
      c * ∑ a, ε (put x R a) * ‖v (put x R a)‖ ^ 2 := by
    let g : Cell Y E := WithLp.toLp 2 fun a => v (put x R a)
    let B := W (put x R none)
    have hB := (IsSelfAdjoint.of_nonneg (hW (put x R none))).isHermitian
    have hF y := (IsSelfAdjoint.of_nonneg (smul_nonneg hb.le (h₀ R y))).isHermitian
    have hcell (a : Option Y) :
        W (put x R a) = B + a.elim 0 (fun y => β • F R y) := by cases a <;> simp [B, adds]
    have hnorm : ‖query V g‖ = ‖g‖ := by
      rw [query, norm_comp]
      calc ‖controlled V (comp g)‖ = ‖comp g‖ := by simp only [PiLp.norm_eq_of_L2, controlled, hV]
           _ = ‖g‖ := norm_comp _
    have heq (a : Option Y) : ε (put x R a) = ε (put x R none) := by
      simpa only [update_put] using hε (put x R none) x hx a
    simp_rw [sliceQuery, hcell, heq]
    rw [← Finset.mul_sum]
    change (∑ a, matrixPotential (B + a.elim 0 (fun y => β • F R y)) * ‖query V g a‖ ^ 2) ≤
      (∑ a, matrixPotential (B + a.elim 0 (fun y => β • F R y)) * ‖g a‖ ^ 2) +
      c * (ε (put x R none) * ∑ a, ‖g a‖ ^ 2)
    rw [slicePotential B hB _ hF, slicePotential B hB _ hF, hnorm, ← PiLp.norm_sq_eq_of_L2]
    have hd := sharpQueryDrift (fun y => logTraceIncrement B (β • F R y))
      (mul_nonneg hæ (he _)) (sharpEffectMoment hb B hB _ (h₀ R) (h₁ R) (avg R))
      V hV g (physicalSlice x U hx f R)
    dsimp [c]
    linarith
  unfold expectedPotential
  rw [sum_slices x, sum_slices x (fun D => matrixPotential (W D) * ‖v D‖ ^ 2),
    sum_slices x (fun D => ε D * ‖v D‖ ^ 2), Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun R _ => slice R

end
end Collision.HiddenDatabase
