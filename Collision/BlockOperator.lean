module

public import Collision.Local
public import Collision.Degree

/-! # The local block test on the accessible register

The output of the test stacks all pairs, proposed labels and inaccessible outcomes
in an ordinary finite-dimensional Hilbert space. Its positive squared operator has
indicator degree at most twice the block length. -/

@[expose] public section
namespace Collision
open Function Finset
open scoped BigOperators ComplexConjugate
noncomputable section

namespace Degree
variable {X Y V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Postcomposition by a (possibly conjugate-linear) map preserves indicator degree. -/
theorem postcompose {d : ℕ} {σ : ℂ →+* ℂ} (L : V →ₛₗ[σ] W) {f : (X → Y) → V}
    (hf : f ∈ atMost X Y V d) : (fun H => L (f H)) ∈ atMost X Y W d := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨s,hs,h⟩ := hf; exact of_depends hs (fun H G e => congrArg L (h H G e))
  | zero => simp only [Pi.zero_apply, map_zero]; exact (atMost X Y W d).zero_mem
  | add f g _ _ hf hg => simpa [Pi.add_def] using (atMost X Y W d).add_mem hf hg
  | smul c f _ h => simpa [Pi.smul_def] using (atMost X Y W d).smul_mem (σ c) h

/-- Reprogramming a fixed set of addresses cannot increase indicator degree. -/
theorem reprogram {d : ℕ} [DecidableEq X] {f : (X → Y) → V} (hf : f ∈ atMost X Y V d)
    (x : X) (z : Y) : (fun H => f (update H x z)) ∈ atMost X Y V d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,h⟩ := hf
    apply of_depends hs
    intro H G hHG
    apply h
    intro i hi
    by_cases e : i=x <;> simp [e, update_of_ne, hHG i hi]
  | zero => exact (atMost X Y V d).zero_mem
  | add f g _ _ hf hg => exact (atMost X Y V d).add_mem hf hg
  | smul c f _ h => exact (atMost X Y V d).smul_mem c h

/-- Indicator degree is bounded coordinatewise in a finite product. -/
theorem finite_components {I : Type*} [Fintype I] {d : ℕ} {f : (X → Y) → I → V}
    (h : ∀ i, (fun H => f H i) ∈ atMost X Y V d) : f ∈ atMost X Y (I → V) d := by
  classical
  let u (i : I) (H : X → Y) := LinearMap.single ℂ (fun _ : I => V) i (f H i)
  have hu : ∀ i, u i ∈ atMost X Y (I → V) d := fun i => postcompose _ (h i)
  have heq : (∑ i, u i) = f := by funext H; simp [u, LinearMap.sum_single_apply]
  exact heq ▸ (atMost X Y (I → V) d).sum_mem (fun i _ => hu i)

end Degree

namespace Circuit
variable {X Y Q B : Type} [Fintype Q] [Fintype B] [DecidableEq X]
abbrev Register (Q : Type) := EuclideanSpace ℂ Q

/-- With the oracle fixed, a block is linear in the input, including through Kraus outcomes. -/
def runLinear {b : ℕ} (P : Circuit X Y Q B b) (H : X → Y) :
    (B → Q → ℂ) →ₗ[ℂ] (History B b → Q → ℂ) where
  toFun u := P.run u H
  map_add' u v := by
    induction P with
    | start => rfl
    | step P O K ih =>
      funext ⟨e,k⟩ q
      let U := fun q => P.run u H e ((O.perm H).symm q)
      let V := fun q => P.run v H e ((O.perm H).symm q)
      simp only [run, ih, Pi.add_apply]
      change (K.map k (U+V)) q = (K.map k U + K.map k V) q
      rw [map_add]
  map_smul' c u := by
    induction P with
    | start => rfl
    | step P O K ih =>
      funext ⟨e,k⟩ q
      let U := fun q => P.run u H e ((O.perm H).symm q)
      simp only [run, ih, Pi.smul_apply, RingHom.id_apply]
      change (K.map k (c • U)) q = (c • K.map k U) q
      rw [map_smul]

omit [DecidableEq X] in
/-- Every individual query amplitude has degree at most the number of oracle calls. -/
theorem run_degree {b : ℕ} (P : Circuit X Y Q B b) (g : B → Q → ℂ) (e : History B b) :
    (fun H => P.run g H e) ∈ Degree.atMost X Y (Q → ℂ) b := by
  classical
  induction P with
  | start => exact Degree.constant (g e)
  | @step b P O K ih =>
    rcases e with ⟨h,k⟩
    apply Degree.postcompose (K.map k)
    apply Degree.finite_components
    intro q
    let A (H : X → Y) (j : Q) : ℂ := if (O.perm H).symm q = j then 1 else 0
    have hA (j : Q) : (fun H => A H j) ∈ Degree.atMost X Y ℂ 1 := by
      cases hq : O.address q with
      | none =>
        apply Degree.of_depends (s := ∅) (by simp)
        intro H G _; simp [A, Query.perm, hq]
      | some x =>
        apply Degree.of_depends (s := {x}) (by simp)
        intro H G hHG; simp [A, Query.perm, hq, hHG x (by simp)]
    let s (j : Q) (H : X → Y) := P.run g H h j * A H j
    have hs (j : Q) : s j ∈ Degree.atMost X Y ℂ (b+1) :=
      Degree.bilinear (LinearMap.mul ℂ ℂ) (Degree.postcompose (LinearMap.proj j) (ih h)) (hA j)
    have heq : (∑ j, s j) = fun H => P.run g H h ((O.perm H).symm q) := by
      funext H; simp [s, A]
    exact heq ▸ (Degree.atMost X Y ℂ (b+1)).sum_mem (fun j _ => hs j)

variable [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq B]

/-- Place a pure input in one initial branch. -/
def seed (κ : B) : Register Q →ₗ[ℂ] (B → Q → ℂ) :=
  (LinearMap.single ℂ (fun _ : B => Q → ℂ) κ).comp (WithLp.linearEquiv 2 ℂ (Q → ℂ)).toLinearMap

abbrev TestOutput (b : ℕ) (X Y B Q : Type) := Register (AddressPair X × (Y × (History B b × Q)))

/-- Stack the block's mixed differences for all pairs, proposed common labels,
and final outcomes. Includes the uniform normalization of the proposed label. -/
def testMap {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) :
    Register Q →L[ℂ] TestOutput b X Y B Q :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨p,z,h,k⟩ =>
      (↑(√(Fintype.card Y : ℝ))⁻¹ : ℂ) * (mixedDiff (fun G => P.runLinear G (seed κ v)) p H z) h k
    map_add' u v := by ext ⟨p,z,h,k⟩; simp [mixedDiff, PiLp.add_apply]; ring
    map_smul' c v := by ext ⟨p,z,h,k⟩; simp [mixedDiff, PiLp.smul_apply]; ring }

/-- The positive operator used in Proposition 4.4 for the two-change term. -/
def testEffect {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  (P.testMap κ H).adjoint.comp (P.testMap κ H)

omit [Nonempty Y] in
theorem testEffect_positive {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) :
    (P.testEffect κ H).IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem norm_testMap {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (v : Register Q) :
    ‖P.testMap κ H v‖ ^ 2 = 𝔼 z, ∑ p, P.atPair (seed κ v) H z p := by
  have hY : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_prod_type, testMap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hY.le,
    ← mul_sum, atPair, mass]
  rw [sum_comm]
  rw [div_eq_inv_mul]
  rfl

/-- The Hilbert-space effect evaluates to the frozen weighted moment on every input. -/
theorem test_quadratic {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (g : (X → Y) → Register Q) :
    (𝔼 H, (inner ℂ (P.testEffect κ H (g H)) (g H)).re) = P.frozenMoment (fun H => seed κ (g H)) := by
  unfold frozenMoment
  apply expect_congr rfl
  intro H _
  rw [testEffect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  change ((‖P.testMap κ H (g H)‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact norm_testMap P κ H (g H)

omit [Nonempty Y] in
private theorem fixed_test_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (v : Register Q) :
    (fun H => P.testMap κ H v) ∈ Degree.atMost X Y (TestOutput b X Y B Q) b := by
  apply Degree.postcompose (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  apply Degree.finite_components
  rintro ⟨p,z,h,k⟩
  let f := fun H => P.run (seed κ v) H h k
  let D := Degree.atMost X Y ℂ b
  have hf : f ∈ D := Degree.postcompose (LinearMap.proj k) (P.run_degree (seed κ v) h)
  have hi := Degree.reprogram hf p.left z
  have hj := Degree.reprogram hf p.right z
  have hij := Degree.reprogram hj p.left z
  exact D.smul_mem ((↑(√(Fintype.card Y : ℝ))⁻¹ : ℂ)) (D.add_mem (D.sub_mem (D.sub_mem hij hi) hj) hf)

omit [Nonempty Y] in
/-- The mixed-difference block map has degree at most the number of slots. -/
theorem testMap_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    (P.testMap κ) ∈ Degree.atMost X Y (Register Q →L[ℂ] TestOutput b X Y B Q) b := by
  let β := (EuclideanSpace.basisFun Q ℂ).toBasis
  let C : (Q → TestOutput b X Y B Q) →ₗ[ℂ] (Register Q →L[ℂ] TestOutput b X Y B Q) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (β.constr ℂ).toLinearMap
  have h := Degree.postcompose C (Degree.finite_components (fun k => fixed_test_degree P κ (β k)))
  have heq (H : X → Y) : C (fun k => P.testMap κ H (β k)) = P.testMap κ H := by
    exact congrArg LinearMap.toContinuousLinearMap ((β.constr ℂ).apply_symm_apply (P.testMap κ H).toLinearMap)
  simpa only [heq] using h

omit [Nonempty Y] in
/-- The (+) block test used in Proposition 4.4 has entrywise degree at most `2*b`. -/
theorem testEffect_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    (P.testEffect κ) ∈ Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b) := by
  let E := Register Q
  let W := TestOutput b X Y B Q
  let C : (W →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] W) →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun A => { toFun := fun B => A.comp B
                          map_add' := fun _ _ => by ext x; simp
                          map_smul' := fun _ _ => by ext x; simp }
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  have hA := P.testMap_degree κ
  have hadj := Degree.postcompose ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap hA
  rw [two_mul]
  exact Degree.bilinear C hadj hA

end Circuit
end
end Collision
