module
public import Collision.BlockTail
/-! The positive block test for independent single-address proposals (Lemma 4.5(ii)). -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

abbrev SingleOutput (b : ℕ) (X Y B Q : Type) := Register (X × Y × History B b × Q)

/-- Stack the single-address differences for all independent proposals and
include the square root of their uniform weight. -/
def singleMap {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) :
    Register Q →L[ℂ] SingleOutput b X Y B Q :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨i,z,h,k⟩ =>
      (↑(√(Fintype.card Y : ℝ))⁻¹ : ℂ) *
        ((P.runLinear (update H i z) (seed κ v)) h k - (P.runLinear H (seed κ v)) h k)
    map_add' u v := by ext ⟨i,z,h,k⟩; simp [PiLp.add_apply]; ring
    map_smul' c v := by ext ⟨i,z,h,k⟩; simp [PiLp.smul_apply]; ring }

/-- The sum over addresses of the mean squared single-address change. -/
def singleEffect {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y) : Register Q →L[ℂ] Register Q :=
  (P.singleMap κ H).adjoint.comp (P.singleMap κ H)

theorem singleEffect_quadratic {b : ℕ} (P : Circuit X Y Q B b) (κ : B) (H : X → Y)
    (v : Register Q) : (inner ℂ (P.singleEffect κ H v) v).re =
      ∑ i, 𝔼 z, ∑ h, mass (P.difference (seed κ v) H z i h) := by
  have hY : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [singleEffect, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change (RCLike.re (inner ℂ (P.singleMap κ H v) (P.singleMap κ H v))) = _
  rw [inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp only [Fintype.sum_prod_type, singleMap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hY.le,
    ← mul_sum, difference, mass]
  rfl

omit [Nonempty Y] in
private theorem singleMap_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    P.singleMap κ ∈ Degree.atMost X Y (Register Q →L[ℂ] SingleOutput b X Y B Q) b := by
  let β := (EuclideanSpace.basisFun Q ℂ).toBasis
  let C : (Q → SingleOutput b X Y B Q) →ₗ[ℂ] (Register Q →L[ℂ] SingleOutput b X Y B Q) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (β.constr ℂ).toLinearMap
  have fixed (v : Register Q) : (fun H => P.singleMap κ H v) ∈ Degree.atMost X Y _ b := by
    apply Degree.postcompose (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
    apply Degree.finite_components
    rintro ⟨i,z,h,k⟩
    let D := Degree.atMost X Y ℂ b
    have hf := Degree.postcompose (LinearMap.proj k) (P.run_degree (seed κ v) h)
    exact D.smul_mem ((↑(√(Fintype.card Y : ℝ))⁻¹ : ℂ)) (D.sub_mem (Degree.reprogram hf i z) hf)
  have h := Degree.postcompose C (Degree.finite_components (fun k => fixed (β k)))
  have heq (H : X → Y) : C (fun k => P.singleMap κ H (β k)) = P.singleMap κ H :=
    congrArg LinearMap.toContinuousLinearMap ((β.constr ℂ).apply_symm_apply (P.singleMap κ H).toLinearMap)
  simpa only [heq] using h

omit [Nonempty Y] in
theorem singleEffect_degree {b : ℕ} (P : Circuit X Y Q B b) (κ : B) :
    P.singleEffect κ ∈ Degree.atMost X Y (Register Q →L[ℂ] Register Q) (2*b) := by
  let E := Register Q
  let W := SingleOutput b X Y B Q
  let comp : (W →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] W) →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun A => { toFun := fun T => A.comp T
                          map_add' := fun _ _ => by ext x; simp
                          map_smul' := fun _ _ => by ext x; simp }
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  have h := P.singleMap_degree κ
  rw [two_mul]
  exact Degree.bilinear comp (Degree.postcompose ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap h) h

theorem singleEffect_tail {b m : ℕ} (P : Circuit X Y Q B b) (κ : B) (hm : 0 < m) :
    (𝔼 H, if 2*(8*(2*m+1)*b : ℝ) < ‖P.singleEffect κ H‖ then (1:ℝ) else 0) ≤
      Fintype.card Q / (2:ℝ)^(2*m) := by
  apply effect_tail hm (P.singleEffect κ) (fun _ => ContinuousLinearMap.isPositive_adjoint_comp_self _)
    (P.singleEffect_degree κ) (by positivity)
  intro g hg
  have hi := Degree.influence_of_degree hg
  have h := P.frozenInfluence_le (fun H => seed κ (g H))
  rw [seed_energy, seed_influence] at h
  simp_rw [P.singleEffect_quadratic κ]
  rw [expect_sum_comm]
  change P.frozenInfluence _ ≤ _
  push_cast at hi
  linarith only [h, hi]

/-- With the paper's normalization `Bᵢ = ΔᵢV/(2b)`, the exceptional threshold
is `4(2m+1)/b`. -/
theorem normalized_single_tail {b m : ℕ} (P : Circuit X Y Q B b) (κ : B) (hb : 0 < b) (hm : 0 < m) :
    (𝔼 H, if 4*(2*m+1)/(b:ℝ) < ‖P.singleEffect κ H‖ / (4*(b:ℝ)^2) then (1:ℝ) else 0) ≤
      Fintype.card Q / (2:ℝ)^(2*m) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have eq (H : X → Y) :
      4*(2*m+1)/(b:ℝ) < ‖P.singleEffect κ H‖ / (4*(b:ℝ)^2) ↔
      2*(8*(2*m+1)*b:ℝ) < ‖P.singleEffect κ H‖ := by
    rw [lt_div_iff₀ (by positivity)]
    field_simp
    ring_nf
  simp_rw [eq]
  exact P.singleEffect_tail κ hm

end
end Collision.Circuit
