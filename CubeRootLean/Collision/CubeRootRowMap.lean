module

public import Collision.CubeRootVisibleBase
import Mathlib.Tactic

/-! # Contractive right factors for basis changes

A table operation acts independently on each discarded history.
Copying a computed sample string is isometric and selecting the
matching string on return is contractive.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset LocalFit PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {I J K Z H A : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype Z] [Fintype H]
    [Fintype A]

def Contract (M : Matrix J K ℂ) := ∀ x, mass (x ᵥ* M) ≤ mass x

theorem Contract.hs_le {M : Matrix J K ℂ} (hm : Contract M) (X : Matrix I J ℂ) :
    hs (X * M) ≤ hs X := sum_le_sum fun i _ => hm (X i)

theorem Contract.mul {M : Matrix J K ℂ} {P : Matrix K I ℂ} (hm : Contract M)
    (hp : Contract P) : Contract (M * P) := by
  intro x
  rw [← Matrix.vecMul_vecMul]
  exact (hp _).trans (hm x)

theorem caps_comp {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (M : Matrix I J ℂ) (R : A → Matrix J K ℂ) (P : A → Matrix K Z ℂ)
    (hM : Contract M) (hP : ∀ i, Contract (P i)) (hR : SingleCap R c ∧ RightCap R (c*m)) :
    SingleCap (fun i => M * R i * P i) c ∧ RightCap (fun i => M * R i * P i) (c*m) := by
  constructor
  · intro i x
    simp only [← Matrix.vecMul_vecMul]
    exact (hP i _).trans ((hR.1 i _).trans (mul_le_mul_of_nonneg_left (hM x) hc))
  · intro x
    simp only [← Matrix.vecMul_vecMul]
    apply (sum_le_sum fun i _ => hP i _).trans
    exact (hR.2 _).trans (mul_le_mul_of_nonneg_left (hM x) (mul_nonneg hc hm))

def onHistory (H : Type) (f : (J → ℂ) →ₗ[ℂ] (K → ℂ)) : Matrix (J × H) (K × H) ℂ :=
  Matrix.of fun a d => if a.2 = d.2 then f (Pi.single a.1 1) d.1 else 0

omit [Fintype K] in
theorem vec_history (f : (J → ℂ) →ₗ[ℂ] (K → ℂ)) (x : J × H → ℂ) (k : K) (h : H) :
    (x ᵥ* onHistory H f) (k,h) = f (fun j => x (j,h)) k := by
  have he : (fun j => x (j,h)) = ∑ j, x (j,h) • Pi.single j (1:ℂ) := by
    funext j
    simp [Pi.single_apply, mul_ite]
  rw [he, map_sum]
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, onHistory, of_apply, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, ite_true, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

omit [Fintype I] [Fintype K] in
theorem mul_history (M : Matrix I (J × H) ℂ) (f : (J → ℂ) →ₗ[ℂ] (K → ℂ))
    (r : I) (k : K) (h : H) :
    (M * onHistory H f) r (k,h) = f (fun j => M r (j,h)) k := vec_history f (M r) k h

theorem contract_history (H : Type) [Fintype H] (f : (J → ℂ) →ₗ[ℂ] (K → ℂ))
    (hf : ∀ x, mass (f x) ≤ mass x) : Contract (onHistory H f) := by
  intro x
  simp only [mass, Fintype.sum_prod_type, vec_history]
  rw [sum_comm, sum_comm (s := (univ : Finset J))]
  exact sum_le_sum fun h _ => hf (fun j => x (j,h))

def attach (s : J → Z) : Matrix J (J × Z) ℂ :=
  Matrix.of fun j p => if j = p.1 ∧ s p.1 = p.2 then 1 else 0

def detach (s : J → Z) : Matrix (J × Z) J ℂ :=
  Matrix.of fun p j => if p = (j,s j) then 1 else 0

omit [Fintype Z] in
theorem vec_attach (s : J → Z) (x : J → ℂ) (p : J × Z) :
    (x ᵥ* attach s) p = if s p.1 = p.2 then x p.1 else 0 := by
  by_cases h : s p.1 = p.2 <;> simp [vecMul,dotProduct,attach,h,mul_ite]

theorem vec_detach (s : J → Z) (x : J × Z → ℂ) (j : J) :
    (x ᵥ* detach s) j = x (j,s j) := by
  simp [vecMul,dotProduct,detach,mul_ite]

omit [Fintype I] in
theorem mul_detach (s : J → Z) (M : Matrix I (J × Z) ℂ) (r : I) (j : J) :
    (M * detach s) r j = M r (j,s j) := vec_detach s (M r) j

omit [Fintype I] [Fintype Z] in
theorem mul_attach (s : J → Z) (M : Matrix I J ℂ) :
    M * attach s = sampleColumns (restrictColumns M s) := by
  ext r p
  exact vec_attach s (M r) p

theorem contract_attach (s : J → Z) : Contract (attach s) := by
  intro x
  simp [mass, Fintype.sum_prod_type, vec_attach, apply_ite (‖·‖), ite_pow]

theorem contract_detach (s : J → Z) : Contract (detach s) := by
  intro x
  simp only [mass, Fintype.sum_prod_type, vec_detach]
  exact sum_le_sum fun j _ => single_le_sum (f := fun a => ‖x (j,a)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (s j))

end
end Collision.CubeRoot.Physical
