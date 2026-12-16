module

public import Collision.MaskAverage
public import Collision.Cross

/-! Jensen's inequality for the pinned phase average, first on a single input
vector, then summed over all oriented pairs across the cut (equation 5.6). -/

@[expose] public section
namespace Collision.PhaseMask.FiniteLaw
open Function Finset Circuit
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B] [DecidableEq B]
  {b : ℕ} {δ c : ℝ} (law : FiniteLaw b δ c)

private theorem weighted_square {Ω E : Type} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (v : Ω → E) :
    ‖∑ i, (w i : ℂ) • v i‖^2 ≤ (∑ i, w i) * ∑ i, w i * ‖v i‖^2 := by
  calc
    _ ≤ (∑ i, ‖(w i : ℂ) • v i‖)^2 := by gcongr; exact norm_sum_le ..
    _ = (∑ i, w i * ‖v i‖)^2 := by simp [norm_smul, abs_of_nonneg, hw]
    _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hw i)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)

private theorem delta_average (D : Circuit X Y Q B b) (j i : X) (κ : B) (z : Y) (H : X → Y)
    (v : Register Q) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∑ ω : law.Table X, (law.pinned j ω : ℂ) •
      (D.filtered (law.sector ω) (law.contract hc hc1 ω)).deltaOp κ i z H v) =
      ((δ:ℂ)*(c:ℂ)^b) • (D.avoid j).deltaOp κ i z H v := by
  ext ⟨h,k⟩
  have h₁ := law.run_average D j hc hc1 (seed κ v) (update H i z) h k
  have h₀ := law.run_average D j hc hc1 (seed κ v) H h k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.smul_apply, deltaOp, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, runLinear, smul_eq_mul,
    mul_sub, sum_sub_distrib]
  rw [h₁, h₀]

theorem avoiding_vector (D : Circuit X Y Q B b) (j i : X) (κ : B) (z : Y) (H : X → Y)
    (v : Register Q) (hδ : 0 < δ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hcb : (1/2:ℝ) ≤ c^b) :
    ‖(D.avoid j).deltaOp κ i z H v‖^2 ≤ (4/δ) *
      ∑ ω : law.Table X, law.pinned j ω *
        ‖(D.filtered (law.sector ω) (law.contract hc hc1 ω)).deltaOp κ i z H v‖^2 := by
  have hw (ω : law.Table X) : 0 ≤ law.pinned j ω := by
    unfold pinned; split <;> first | exact law.nonneg_table hδ.le ω | exact le_rfl
  have h := weighted_square (law.pinned j) hw (fun ω =>
    (D.filtered (law.sector ω) (law.contract hc hc1 ω)).deltaOp κ i z H v)
  rw [law.delta_average D j i κ z H v hc hc1, show ∑ ω, law.pinned j ω = δ from law.marginal j] at h
  simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hδ.le, abs_of_nonneg hc] at h
  have lo : (δ/2)*‖(D.avoid j).deltaOp κ i z H v‖ ≤
      δ*c^b*‖(D.avoid j).deltaOp κ i z H v‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hcb hδ.le]
  have h' := (pow_le_pow_left₀ (by positivity) lo 2).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  apply le_of_mul_le_mul_left (a := δ) _ hδ
  nlinarith only [h']

variable [Fintype Y]

/-- Sum the masked avoiding cost over the branch vectors produced by the prefix.
Each mask retains precisely those terms whose first address is erased. -/
theorem avoiding_average {t : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (κ : B) (init : B → Q → ℂ) (hδ : 0 < δ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hcb : (1/2:ℝ) ≤ c^b) :
    L.crossEnergy init (fun p => (D.avoid p.left).deltaOp κ p.right) ≤
    (4/δ) * ∑ ω : law.Table X, law.weightTable ω *
      ∑ p : AddressPair X, if ω p.left = none then
        𝔼 H, 𝔼 a, ∑ h,
          ‖(D.filtered (law.sector ω) (law.contract hc hc1 ω)).deltaOp κ p.right (H p.left) H
            (L.prefixDelta init H p.left a h)‖^2 else 0 := by
  let f (ω : law.Table X) (p : AddressPair X) (H : X → Y) (a : Y) (h : History B t) :=
    ‖(D.filtered (law.sector ω) (law.contract hc hc1 ω)).deltaOp κ p.right (H p.left) H
      (L.prefixDelta init H p.left a h)‖^2
  let A (ω : law.Table X) (p : AddressPair X) := 𝔼 H, 𝔼 a, ∑ h, f ω p H a h
  have e (p : AddressPair X) :
      (𝔼 H, 𝔼 a, ∑ h, ‖(D.avoid p.left).deltaOp κ p.right (H p.left) H
        (L.prefixDelta init H p.left a h)‖^2) ≤ (4/δ) * ∑ ω, law.pinned p.left ω * A ω p := by
    have hp := expect_le_expect (s := univ) fun H _ => expect_le_expect (s := univ) fun a _ =>
      sum_le_sum (s := univ) fun h _ => law.avoiding_vector D p.left p.right κ (H p.left) H
        (L.prefixDelta init H p.left a h) hδ hc hc1 hcb
    change _ ≤ 𝔼 H, 𝔼 a, ∑ h, (4/δ) * ∑ ω, law.pinned p.left ω * f ω p H a h at hp
    simp only [← mul_sum, ← mul_expect, expect_sum_comm, A] at hp ⊢
    convert hp using 1
    congr 1
    rw [sum_comm]
    simp only [← mul_sum]
  apply (sum_le_sum (s := univ) fun p _ => e p).trans_eq
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hp : ω p.left = none <;> simp [pinned, hp, A, f]

end
end Collision.PhaseMask.FiniteLaw
