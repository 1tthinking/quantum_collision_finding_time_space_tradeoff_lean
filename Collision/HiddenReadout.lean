module

public import Collision.CenteredTest
public import Collision.HiddenPrefix

/-! # Reading the hidden database (Section 5.3)

The reprogrammed half of an incoming difference sees a fresh hidden label. The
unreprogrammed half is exactly the nonblank compressed amplitude at that address.
The corresponding sum of test probabilities is controlled by the norm of the sum
of the positive effects stored at the hidden labels. -/

@[expose] public section
namespace Collision.HiddenDatabase
open Finset Function PartialCompression Circuit
open scoped Matrix.Norms.L2Operator BigOperators
noncomputable section
variable {X Y I B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype I] [Fintype B] {d : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The independent and fully correlated terms for one fixed hidden address. -/
theorem split_hidden_test (A : Database X Y → Y → Register (Fin d) →L[ℂ] W) (j : X)
    (ignores : ∀ D a, A (update D j a) = A D)
    (u : ℝ) (avg : ∀ D v, (𝔼 z, ‖A D z v‖^2) ≤ u*‖v‖^2) (f : (X → Y) → Register (Fin d)) :
    (𝔼 H, 𝔼 a, ‖A (labelEmbedding X Y H) (H j) (f (update H j a) - f H)‖^2) ≤
    2*((𝔼 H, ‖A (labelEmbedding X Y H) (H j) (centered j f H)‖^2) +
        u*(𝔼 H, ‖centered j f H‖^2)) := by
  let T (H : X → Y) := A (labelEmbedding X Y H)
  have hT (H : X → Y) (a : Y) : T (update H j a) = T H := by
    change A (labelEmbedding _ _ _) = _
    rw [← embed_update]; exact ignores _ _
  have hc (H : X → Y) (a : Y) : f (update H j a) - f H = centered j f (update H j a) - centered j f H := by
    simp [centered, update_idem]
  have hpoint (H : X → Y) (a : Y) : ‖T H (H j) (f (update H j a) - f H)‖^2 ≤
      2*(‖T H (H j) (centered j f H)‖^2 + ‖T H (H j) (centered j f (update H j a))‖^2) := by
    rw [hc, map_sub]
    let v := T H (H j) (centered j f H)
    let w := T H (H j) (centered j f (update H j a))
    change ‖w-v‖^2 ≤ 2*(‖v‖^2+‖w‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w v) 2, sq_nonneg (‖w‖-‖v‖)]
  have independent : (𝔼 H, 𝔼 a, ‖T H (H j) (centered j f (update H j a))‖^2) ≤
      u*(𝔼 H, ‖centered j f H‖^2) := by
    rw [swap_resampling j, mul_expect]
    simp only [hT, update_self, update_idem, update_eq_self]
    exact expect_le_expect fun H _ => avg _ _
  have h := expect_le_expect (s := univ) fun H _ => expect_le_expect (s := univ) fun a _ => hpoint H a
  simp only [← mul_expect, expect_add_distrib, Fintype.expect_const] at h
  exact h.trans (by change _ ≤ 2* ((𝔼 H, ‖T H (H j) (centered j f H)‖^2) + _); linarith only [independent])

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
/-- Squared norms of all hidden-label tests sum to the quadratic form of the weight. -/
theorem tests_le_weight (U : Finset X) (D : Database X Y) (A : Y → Register (Fin d) →L[ℂ] W)
    (F : Y → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ y v, ‖A y v‖^2 = (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F y) v) v).re) (v : Register (Fin d)) :
    (∑ j ∈ U, (D j).elim 0 (fun y => ‖A y v‖^2)) ≤ ‖weight U (fun _ => F) D‖ * ‖v‖^2 := by
  let M := weight U (fun _ => F) D
  have heq : (∑ j ∈ U, (D j).elim 0 (fun y => ‖A y v‖^2)) =
      (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v) v).re := by
    simp only [M, weight, map_sum, sum_apply, sum_inner, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    cases hj : D j with
    | none => simp
    | some y => exact hA y v
  rw [heq]
  calc _ ≤ ‖inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v) v‖ := Complex.re_le_norm _
       _ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v‖ * ‖v‖ := norm_inner_le_norm _ _
       _ ≤ _ := by change _ ≤ ‖M‖*‖v‖^2; rw [Matrix.cstar_norm_def, sq, ← mul_assoc]; gcongr; exact ContinuousLinearMap.le_opNorm ..

/-- Equation (5.8), after conditioning on arbitrary outside phase data. -/
theorem centered_tests_le (U : Finset X) (A : Database X Y → Y → Register (Fin d) →L[ℂ] W)
    (F : Database X Y → Y → Matrix (Fin d) (Fin d) ℂ)
    (ignores : ∀ j ∈ U, ∀ D a, A (update D j a) = A D)
    (hA : ∀ D y v, ‖A D y v‖^2 = (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F D y) v) v).re)
    (f : (X → Y) → Register (Fin d)) :
    (∑ j ∈ U, ∑ H, ‖A (labelEmbedding X Y H) (H j) (centered j f H)‖^2) ≤
      ∑ D, ‖weight U (fun _ => F D) D‖ * ‖encode U.toList f D‖^2 := by
  let _ : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  let T (j : X) (D : Database X Y) : Register (Fin d) →ₗ[ℝ] W := (D j).elim 0 (fun y => (A D y).restrictScalars ℝ |>.toLinearMap)
  have hT (j : X) (hj : j ∈ U) :
      (∑ H, ‖A (labelEmbedding X Y H) (H j) (centered j f H)‖^2) =
      ∑ D : Database X Y, (D j).elim 0 (fun y => ‖A D y (encode U.toList f D)‖^2) := by
    have h := centered_test (W := W) U.toList U.nodup_toList j (mem_toList.mpr hj) (T j)
      (fun D hD => by simp [T, hD]) (fun k hk hkj D a => by
        simp [T, update_of_ne hkj.symm, ignores k (mem_toList.mp hk) D a]) f
    change (∑ H, ‖A (labelEmbedding X Y H) (H j) (centered j f H)‖^2) = _ at h
    rw [h]
    apply sum_congr rfl
    intro D _
    cases hj : D j <;> simp [T, hj, encode]
  calc _ = ∑ j ∈ U, ∑ D : Database X Y, (D j).elim 0 (fun y => ‖A D y (encode U.toList f D)‖^2) := sum_congr rfl hT
       _ = _ := sum_comm
       _ ≤ _ := sum_le_sum fun D _ => tests_le_weight U D (A D) (F D) (hA D) _

end
end Collision.HiddenDatabase
