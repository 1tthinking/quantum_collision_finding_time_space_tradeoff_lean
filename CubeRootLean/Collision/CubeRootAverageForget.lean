module

public import Collision.CubeRootCharge
public import Collision.CubeRootForget
public import Collision.CubeRootContinuity
public import Collision.CubeRootDomination
import Mathlib.Tactic

/-! # Stability of the average after forgetting a block index

Averaging the block estimates charges their total error to the decrease
of relative entropy. For concatenated input matrices the common fit is
exactly the corresponding block of the pooled output.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    [DecidableEq I] [DecidableEq K] {u : ℝ}
    (X : D → Matrix I J ℂ) (Y : D → Matrix I K ℂ)

theorem average_error_sum (Z : ℝ → Matrix I I ℂ) {g : ℝ → ℝ} (hu : 0 < u)
    (hz : ContinuousOn Z (Set.Ioi 0))
    (hb : ∀ s, 0 < s → (∑ i, err (gram (Y i))
      (fit (gram_pos (X i)) (gram_pos (Y i)) s - Z s)) ≤ s * g s)
    (hi : IntegrableOn g (Set.Ioi 0)) :
    (∑ i, hs (X i * average (X i) (Y i) u - averageOutput (Y i) Z u)) ≤
      8 * ∫ s in Set.Ioi 0, g s := by
  let e (i : D) (s : ℝ) :=
    err (gram (Y i)) (fit (gram_pos (X i)) (gram_pos (Y i)) s - Z s)
  have hint (i : D) (_ : i ∈ univ) :
      IntervalIntegrable (fun a : ℝ => ((1+a)/a)^2 * e i (a*u^2)) volume 1 2 := by
    have h1 : ContinuousOn (fun a => X i * multiplier (X i) (Y i) a u) (Set.Icc 1 2) :=
      ((continuous_const (y := X i)).matrix_mul continuous_id).comp_continuousOn
        (continuousOn_multiplier (X i) (Y i) hu)
    have h2 := continuousOn_produced (Y i) Z hu hz
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    apply (continuous_hs.comp_continuousOn (h1.sub h2)).congr
    intro a ha
    exact (output_err (X i) (Y i) Z (zero_lt_one.trans_le ha.1) hu).symm
  apply (sum_le_sum fun i _ => output_le (X i) (Y i) Z hu hz).trans
  rw [← intervalIntegral.integral_finsetSum hint]
  simp only [← Finset.mul_sum]
  exact charge (e := fun s => ∑ i, e i s) hu
    (fun _ _ => sum_nonneg fun i _ => err_nonneg (gram_pos (Y i)) _) hb hi

theorem average_forget (hu : 0 < u)
    (hsup : ∀ i, supported (gram_pos (X i)) (gram_pos (Y i)))
    (hsupSum : supported (sum_pos fun i => gram_pos (X i)) (sum_pos fun i => gram_pos (Y i))) :
    (∑ i, hs (X i * average (X i) (Y i) u -
      averageOutput (Y i) (fit (sum_pos fun j => gram_pos (X j))
        (sum_pos fun j => gram_pos (Y j))) u)) ≤
      8 * ((∑ i, relative (gram_pos (X i)) (gram_pos (Y i))) -
        relative (sum_pos fun j => gram_pos (X j)) (sum_pos fun j => gram_pos (Y j))) := by
  let hq := fun i => gram_pos (X i)
  let hp := fun i => gram_pos (Y i)
  obtain ⟨hi, he⟩ := forget_integral hq hp hsup hsupSum
  rw [← he]
  exact average_error_sum X Y _ hu (continuousOn_fit _ _)
    (fun _ hs => forget_error hq hp hs) hi

omit [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] in
/-- The columns of each block are retained with their original indices. -/
def pool (X : D → Matrix I J ℂ) : Matrix I (D × J) ℂ :=
  Matrix.of fun i p => X p.1 i p.2

omit [Fintype I] [DecidableEq I] in
theorem pool_gram : gram (pool X) = ∑ i, gram (X i) := by
  ext i j
  simp only [gram, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, pool, Matrix.of_apply]

variable [DecidableEq D]

private theorem fit_congr {Q Q' P P' : Matrix I I ℂ} (hq : Q.PosSemidef)
    (hp : P.PosSemidef) (hq' : Q'.PosSemidef) (hp' : P'.PosSemidef)
    (e : Q = Q') (f : P = P') : fit hq hp = fit hq' hp' := by
  subst Q' P'
  rfl

theorem pool_output (hu : 0 < u) (i : D) :
    (pool X * average (pool X) (pool Y) u).submatrix id (Prod.mk i) =
      averageOutput (Y i) (fit (sum_pos fun j => gram_pos (X j))
        (sum_pos fun j => gram_pos (Y j))) u := by
  let L : Matrix I (D × K) ℂ →ₗ[ℝ] Matrix I K ℂ :=
    { toFun := fun A => A.submatrix id (Prod.mk i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : ContinuousOn (fun a => pool X * multiplier (pool X) (pool Y) a u)
      (Set.Icc 1 2) :=
    ((continuous_const (y := pool X)).matrix_mul continuous_id).comp_continuousOn
      (continuousOn_multiplier (pool X) (pool Y) hu)
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  rw [mul_average _ _ hu, averageOutput]
  refine (L.toContinuousLinearMap.intervalIntegral_comp_comm
    (hi.intervalIntegrable_of_Icc h12)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le h12] at ha
  have hfit : fit (gram_pos (pool X)) (gram_pos (pool Y)) =
      fit (sum_pos fun j => gram_pos (X j)) (sum_pos fun j => gram_pos (Y j)) := by
    exact fit_congr _ _ _ _ (pool_gram X) (pool_gram Y)
  dsimp only
  rw [multiplier_output _ _ (zero_lt_one.trans_le ha.1) hu, hfit]
  rfl

omit [DecidableEq K] [DecidableEq D] in
theorem supported_pool (h : ∀ i, ∃ R : Matrix J K ℂ, Y i = X i * R) :
    supported (sum_pos fun i => gram_pos (X i)) (sum_pos fun i => gram_pos (Y i)) := by
  apply supported_of_ker
  intro x hx
  rw [← pool_gram X, gram, Matrix.self_mul_conjTranspose_mulVec_eq_zero] at hx
  rw [Matrix.sum_mulVec]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨R, hr⟩ := h i
  rw [hr, gram]
  apply ker_right
  rw [Matrix.self_mul_conjTranspose_mulVec_eq_zero]
  funext j
  exact congrFun hx (i,j)

private theorem relative_congr {Q Q' P P' : Matrix I I ℂ} (hq : Q.PosSemidef)
    (hp : P.PosSemidef) (hq' : Q'.PosSemidef) (hp' : P'.PosSemidef)
    (e : Q = Q') (f : P = P') : relative hq hp = relative hq' hp' := by
  subst Q' P'
  rfl

/-- For a family of right multiplications, kernel inclusion holds both
blockwise and after concatenation. Both sides compare the actual fits. -/
theorem average_forget_pool (hu : 0 < u) (h : ∀ i, ∃ R : Matrix J K ℂ, Y i = X i * R) :
    (∑ i, hs (X i * average (X i) (Y i) u -
      (pool X * average (pool X) (pool Y) u).submatrix id (Prod.mk i))) ≤
      8 * ((∑ i, relative (gram_pos (X i)) (gram_pos (Y i))) -
        relative (gram_pos (pool X)) (gram_pos (pool Y))) := by
  have hsup (i : D) : supported (gram_pos (X i)) (gram_pos (Y i)) := by
    obtain ⟨R, hr⟩ := h i
    rw [hr]
    exact supported_right _ _
  have he := relative_congr (gram_pos (pool X)) (gram_pos (pool Y))
    (sum_pos fun i => gram_pos (X i)) (sum_pos fun i => gram_pos (Y i))
    (pool_gram X) (pool_gram Y)
  simp_rw [pool_output X Y hu, he]
  exact average_forget X Y hu hsup (supported_pool X Y h)

end
end Collision.CubeRoot.LocalFit
