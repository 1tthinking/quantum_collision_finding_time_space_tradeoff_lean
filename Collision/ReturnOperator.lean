module

public import Collision.SingleTail
public import Collision.MaskFilter
public import Collision.SingleChange

/-! The two revisit tests in Lemma 5.3, specialized to collisions. The operator
for a return to address `j` is the difference between the original and
`j`-avoiding blocks, both reprogrammed at the other address. We work before
division by `2b`. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

abbrev BranchOutput (b : ℕ) (B Q : Type) := Register (History B b × Q)

/-- One-address change of a block at a fixed replacement. -/
def deltaOp {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (i : X) (z : Y) (H : X → Y) :
    Register Q →L[ℂ] BranchOutput b B Q :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨h,k⟩ =>
      P.runLinear (update H i z) (seed κ v) h k - P.runLinear H (seed κ v) h k
    map_add' u v := by ext ⟨h,k⟩; simp [PiLp.add_apply]; abel
    map_smul' c v := by ext ⟨h,k⟩; simp [PiLp.smul_apply]; ring }

/-- Unnormalized revisit difference. The first address is avoided, and the
second is where the oracle is reprogrammed. -/
def returnOp {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (p : AddressPair X) (z : Y) (H : X → Y) :
    Register Q →L[ℂ] BranchOutput b B Q :=
  P.deltaOp κ p.right z H - (P.avoid p.left).deltaOp κ p.right z H

omit [Fintype X] [Fintype Y] [Nonempty Y] in
/-- Fixing the avoided address leaves exactly a mixed difference of the full block. -/
theorem return_update {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (p : AddressPair X)
    (z : Y) (H : X → Y) (v : Register Q) :
    ‖P.returnOp κ p z (update H p.left z) v - P.returnOp κ p z H v‖ ^ 2 =
      P.atPair (seed κ v) H z p := by
  have e : P.returnOp κ p z (update H p.left z) v - P.returnOp κ p z H v =
      WithLp.toLp 2 (fun k : History B b × Q =>
        (mixedDiff (fun G => P.run (seed κ v) G k.1) p H z) k.2) := by
    ext ⟨h,k⟩
    simp only [returnOp, sub_apply, PiLp.sub_apply, deltaOp,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      runLinear, mixedDiff, Pi.add_apply, Pi.sub_apply]
    rw [update_comm p.distinct, P.avoid_ignores, P.avoid_ignores,
      update_comm p.distinct.symm]
    abel
  rw [e, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem op_degree_of_vectors {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {d : ℕ} (A : (X → Y) → Register Q →L[ℂ] W) (h : ∀ v, (fun H => A H v) ∈ Degree.atMost X Y W d) :
    A ∈ Degree.atMost X Y _ d := by
  let β := (EuclideanSpace.basisFun Q ℂ).toBasis
  let C : (Q → W) →ₗ[ℂ] (Register Q →L[ℂ] W) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (β.constr ℂ).toLinearMap
  have hv := Degree.postcompose C (Degree.finite_components fun q => h (β q))
  have he (H : X → Y) : C (fun q => A H (β q)) = A H :=
    congrArg LinearMap.toContinuousLinearMap ((β.constr ℂ).apply_symm_apply (A H).toLinearMap)
  simpa only [he] using hv

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private theorem deltaOp_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (i : X) (z : Y) :
    P.deltaOp κ i z ∈ Degree.atMost X Y _ b := by
  apply op_degree_of_vectors
  intro v
  apply Degree.postcompose (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  apply Degree.finite_components
  rintro ⟨h,k⟩
  have h := Degree.postcompose (LinearMap.proj k) (P.run_degree (seed κ v) h)
  exact (Degree.atMost X Y ℂ b).sub_mem (Degree.reprogram h i z) h

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem returnOp_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (p : AddressPair X) (z : Y) :
    P.returnOp κ p z ∈ Degree.atMost X Y _ b :=
  by
    change (P.deltaOp κ p.right z - (P.avoid p.left).deltaOp κ p.right z) ∈ _
    exact (Degree.atMost X Y (Register Q →L[ℂ] BranchOutput b B Q) b).sub_mem (P.deltaOp_degree κ p.right z) ((P.avoid p.left).deltaOp_degree κ p.right z)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def gram (T : Register Q →L[ℂ] W) := T.adjoint.comp T

theorem gram_quad (T : Register Q →L[ℂ] W) (v : Register Q) :
    (inner ℂ (gram T v) v).re = ‖T v‖^2 := by
  rw [gram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem gram_degree {d : ℕ} {T : (X → Y) → Register Q →L[ℂ] W}
    (ht : T ∈ Degree.atMost X Y _ d) : (fun H => gram (T H)) ∈ Degree.atMost X Y _ (2*d) := by
  let V := Register Q
  let comp : (W →L[ℂ] V) →ₗ[ℂ] (V →L[ℂ] W) →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun := fun A => {toFun := fun B => A.comp B
                         map_add' := fun _ _ => by ext x; simp
                         map_smul' := fun _ _ => by ext x; simp}
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  rw [two_mul]
  exact Degree.bilinear comp (Degree.postcompose ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap ht) ht

omit [Fintype X] [DecidableEq X] [Nonempty Y] in
private theorem selected_degree {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (j : X) (A : Y → (X → Y) → V) (h : ∀ z, A z ∈ Degree.atMost X Y V d) :
    (fun H => A (H j) H) ∈ Degree.atMost X Y V (d+1) := by
  classical
  let w (z : Y) (H : X → Y) : ℂ := if H j = z then 1 else 0
  have hw (z) : w z ∈ Degree.atMost X Y ℂ 1 :=
    Degree.of_depends (s := {j}) (by simp) (fun H G he => by simp [w, he j (by simp)])
  let D := Degree.atMost X Y V (d+1)
  have hd (z) : (fun H => w z H • A z H) ∈ D := by
    rw [show D = Degree.atMost X Y V (1+d) by simp [D, Nat.add_comm]]
    exact Degree.bilinear (Algebra.lsmul ℂ ℂ V).toLinearMap (hw z) (h z)
  have he : (∑ z, fun H => w z H • A z H) = fun H => A (H j) H := by
    funext H
    simp [w, ite_smul]
  exact he ▸ D.sum_mem fun z _ => hd z

/-- The reprogrammed and original positive effects `Q₀,Q₁` of Lemma 5.3. -/
def returnEffect0 {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  (Complex.ofReal ((Fintype.card Y : ℝ)⁻¹)) • ∑ p : AddressPair X, ∑ a : Y, gram (P.returnOp κ p a (update H p.left a))

def returnEffect1 {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  ∑ p : AddressPair X, gram (P.returnOp κ p (H p.left) H)

omit [Nonempty Y] in
theorem returnEffect0_positive {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) :
    (P.returnEffect0 κ H).IsPositive :=
  (ContinuousLinearMap.isPositive_sum _ (fun _ _ => ContinuousLinearMap.isPositive_sum _ (fun _ _ =>
    ContinuousLinearMap.isPositive_adjoint_comp_self _))).smul_of_nonneg (by
      exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)))

omit [Fintype Y] [Nonempty Y] in
theorem returnEffect1_positive {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) :
    (P.returnEffect1 κ H).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun _ _ => ContinuousLinearMap.isPositive_adjoint_comp_self _)

omit [Nonempty Y] in
theorem returnEffect0_quad {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (v : Register Q) :
    (inner ℂ (P.returnEffect0 κ H v) v).re = ∑ p : AddressPair X, 𝔼 a, ‖P.returnOp κ p a (update H p.left a) v‖ ^ 2 := by
  simp only [returnEffect0, smul_apply, sum_apply, inner_smul_left, Complex.conj_ofReal, sum_inner,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, gram_quad, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

omit [Fintype Y] [Nonempty Y] in
theorem returnEffect1_quad {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (v : Register Q) :
    (inner ℂ (P.returnEffect1 κ H v) v).re = ∑ p : AddressPair X, ‖P.returnOp κ p (H p.left) H v‖ ^ 2 := by
  simp only [returnEffect1, sum_apply, sum_inner, Complex.re_sum, gram_quad]

omit [Nonempty Y] in
theorem returnEffect0_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    P.returnEffect0 κ ∈ Degree.atMost X Y _ (2*b) := by
  let D := Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b)
  have h (p : AddressPair X) (z : Y) :
      (fun H => gram (P.returnOp κ p z (update H p.left z))) ∈ D :=
    gram_degree (Degree.reprogram (P.returnOp_degree κ p z) p.left z)
  have eq : P.returnEffect0 κ = (Complex.ofReal ((Fintype.card Y : ℝ)⁻¹)) •
      ∑ p : AddressPair X, ∑ z : Y, (fun H => gram (P.returnOp κ p z (update H p.left z))) := by
    funext H; simp [returnEffect0]
  rw [eq]
  exact D.smul_mem (Complex.ofReal ((Fintype.card Y : ℝ)⁻¹)) (D.sum_mem (t := univ)
      (fun p _ => D.sum_mem (t := univ) (fun a _ => h p a)))

omit [Nonempty Y] in
theorem returnEffect1_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    P.returnEffect1 κ ∈ Degree.atMost X Y _ (2*b+1) := by
  let D := Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b+1)
  have h (p : AddressPair X) : (fun H => gram (P.returnOp κ p (H p.left) H)) ∈ D :=
    selected_degree p.left (fun z H => gram (P.returnOp κ p z H)) (fun z => gram_degree (P.returnOp_degree κ p z))
  have eq : P.returnEffect1 κ = ∑ p : AddressPair X, (fun H => gram (P.returnOp κ p (H p.left) H)) := by
    funext H; simp [returnEffect1]
  rw [eq]
  exact D.sum_mem (t := univ) (fun p _ => h p)

end
end Collision.Circuit
