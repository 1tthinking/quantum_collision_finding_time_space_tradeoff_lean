module

public import Collision.SharpHidden
public import Collision.DiagonalBlockCore
public import Collision.MaskedReduction
import Mathlib.Tactic

/-! # From the centered diagonal cross term to the hidden-input estimate -/

@[expose] public section
namespace Collision.PhaseMask.FiniteLaw
open Function Finset Circuit HiddenDatabase PartialCompression
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B] [DecidableEq B]
  {b t : ℕ} {δ c : ℝ} (law : FiniteLaw b δ c)

private theorem sharpSquare {Ω E : Type} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (v : Ω → E) :
    ‖∑ i, (w i : ℂ) • v i‖^2 ≤ (∑ i, w i) * ∑ i, w i * ‖v i‖^2 := by
  calc
    _ ≤ (∑ i, ‖(w i : ℂ) • v i‖)^2 := by gcongr; exact norm_sum_le ..
    _ = (∑ i, w i * ‖v i‖)^2 := by simp [norm_smul, abs_of_nonneg, hw]
    _ ≤ _ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hw i)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)

private theorem sharpDeltaAverage (D : Circuit X Y Q B b) (j i : X) (κ : B) (z : Y) (H : X → Y)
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

private theorem sharpAvoidingVector (D : Circuit X Y Q B b) (j i : X) (κ : B) (z : Y) (H : X → Y)
    (v : Register Q) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖(D.avoid j).deltaOp κ i z H v‖^2 ≤ ((c^(2*b))⁻¹/δ) *
      ∑ ω : law.Table X, law.pinned j ω *
        ‖(D.filtered (law.sector ω) (law.contract hc.le hc1 ω)).deltaOp κ i z H v‖^2 := by
  have hw (ω : law.Table X) : 0 ≤ law.pinned j ω := by
    unfold pinned; split <;> first | exact law.nonneg_table hδ.le ω | exact le_rfl
  have h := sharpSquare (law.pinned j) hw (fun ω =>
    (D.filtered (law.sector ω) (law.contract hc.le hc1 ω)).deltaOp κ i z H v)
  rw [law.sharpDeltaAverage D j i κ z H v hc.le hc1, show ∑ ω, law.pinned j ω = δ from law.marginal j] at h
  simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hδ.le, abs_of_nonneg hc.le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := δ) _ hδ
  rw [Nat.mul_comm 2 b, pow_mul]
  nlinarith only [h]

variable [Fintype Y] [Nonempty Y]

omit [Fintype X] [DecidableEq B] [Nonempty Y] in
private theorem centered_eq (L : Circuit X Y Q B t) (init : B → Q → ℂ) (h : History B t)
    (j : X) (H : X → Y) :
    (WithLp.toLp 2 (centerVec (fun G => L.run init G h) j H) : Register Q) =
      centered j (state L init h) H := by
  ext q
  simp only [centerVec, centered, state, Extraction.mean, PiLp.sub_apply,
    Pi.sub_apply, Finset.expect, card_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv,
    NNRat.cast_natCast, PiLp.smul_apply, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

omit [Nonempty Y] in
private theorem sharpAvoidingAverage (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (κ : B) (init : B → Q → ℂ) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) :
    L.diagX D κ init ≤ ((c^(2*b))⁻¹/δ) * ∑ ω : law.Table X, law.weightTable ω *
      ∑ p : AddressPair X, if ω p.left = none then
        𝔼 H, ∑ h, ‖(D.filtered (law.sector ω) (law.contract hc.le hc1 ω)).deltaOp κ p.right
          (H p.left) H (centered p.left (state L init h) H)‖^2 else 0 := by
  let f (ω : law.Table X) (p : AddressPair X) (H : X → Y) (h : History B t) :=
    ‖(D.filtered (law.sector ω) (law.contract hc.le hc1 ω)).deltaOp κ p.right (H p.left) H
      (centered p.left (state L init h) H)‖^2
  let A (ω : law.Table X) (p : AddressPair X) := 𝔼 H, ∑ h, f ω p H h
  have e (p : AddressPair X) :
      (𝔼 H, ∑ h, ‖(D.avoid p.left).deltaOp κ p.right (H p.left) H
        (centered p.left (state L init h) H)‖^2) ≤
      ((c^(2*b))⁻¹/δ) * ∑ ω, law.pinned p.left ω * A ω p := by
    have hp := expect_le_expect (s := univ) fun H _ =>
      sum_le_sum (s := univ) fun h _ => law.sharpAvoidingVector D p.left p.right κ (H p.left) H
        (centered p.left (state L init h) H) hδ hc hc1
    change _ ≤ 𝔼 H, ∑ h, ((c^(2*b))⁻¹/δ) * ∑ ω, law.pinned p.left ω * f ω p H h at hp
    simp only [← mul_sum, ← mul_expect, expect_sum_comm, A] at hp ⊢
    convert hp using 1
    congr 1
    rw [sum_comm]
    simp only [← mul_sum]
  simp only [diagX, centered_eq]
  apply (sum_le_sum (s := univ) fun p _ => e p).trans_eq
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hp : ω p.left = none <;> simp [pinned, hp, A, f]

omit [Nonempty Y] in
private theorem centeredRows (L : Circuit X Y Q B t) (P : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (U : Finset X) (hb : 0 < b) :
    (∑ p : AddressPair X, if p.left ∈ U then
       𝔼 H, ∑ h, ‖P.deltaOp κ p.right (H p.left) H (centered p.left (state L init h) H)‖^2 else 0) ≤
    4*(b:ℝ)^2 * ∑ j ∈ U, 𝔼 H, ∑ h, ‖P.labelMap κ H (H j) (centered j (state L init h) H)‖^2 := by
  let f (j i : X) := 𝔼 H, ∑ h, ‖P.deltaOp κ i (H j) H (centered j (state L init h) H)‖^2
  let F (j i : X) := if j ∈ U then f j i else 0
  apply (Query.sum_pairs_le F (fun j i => by dsimp [F,f]; split <;> positivity)).trans_eq
  simp only [F, ← ite_sum_zero, sum_ite_mem, univ_inter, mul_sum, mul_expect]
  apply sum_congr rfl
  intro j _
  simp only [f, ← expect_sum_comm]
  apply expect_congr rfl; intro H _
  rw [sum_comm]
  apply sum_congr rfl; intro h _
  rw [labelMap_sq, mul_div_cancel₀ _ (by positivity)]

omit [Nonempty Y] in
theorem sharpMaskAverage (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (y₀ : Y)
    (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) :
    L.diagX D κ init ≤
      4*(b:ℝ)^2*(c^(2*b))⁻¹/δ * ∑ ω : law.Table X, law.weightTable ω *
        ∑ j ∈ law.hidden ω, 𝔼 H, ∑ h,
          ‖(D.filtered (law.sector ω) (law.contract hc.le hc1 ω)).labelMap κ
            (outsideTable (law.hidden ω) y₀ (labelEmbedding X Y H)) (H j)
            (centered j (state L init h) H)‖^2 := by
  apply (law.sharpAvoidingAverage L D κ init hδ hc hc1).trans
  rw [show 4*(b:ℝ)^2*(c^(2*b))⁻¹/δ = ((c^(2*b))⁻¹/δ) * (4*(b:ℝ)^2) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have row := centeredRows L (D.filtered (law.sector ω) (law.contract hc.le hc1 ω)) κ init
    (law.hidden ω) hb
  simp only [mem_hidden] at row
  rw [mul_left_comm (4*(b:ℝ)^2)]
  apply mul_le_mul_of_nonneg_left _ (law.nonneg_table hδ.le ω)
  simp only [D.filtered_labelMap_outside (law.sector ω) (law.contract hc.le hc1 ω) κ
    (law.hidden ω) y₀ (law.hidden_sector ω)]
  exact row

end
end Collision.PhaseMask.FiniteLaw

namespace Collision.Circuit
open Function Finset PhaseMask HiddenDatabase PartialCompression
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {d b t : ℕ} [Nonempty (Fin d)] {δ c β u : ℝ}

/-- The precise uniform second-moment hypothesis for a filtered physical block.
The tilt does not refer to the prefix, measurements, or any block progress. -/
def LabelMomentBound (D : Circuit X Y (Fin d) B b) (κ : B) (δ c u : ℝ) : Prop :=
  ∀ (law : FiniteLaw b δ c) (hc : 0 ≤ c) (hc1 : c ≤ 1) (y₀ : Y),
    ∃ ε : law.Table X → (X → Y) → ℝ, (∀ ω H, 0 ≤ ε ω H) ∧
      (∀ ω H, TestMoment ((D.filtered (law.sector ω) (law.contract hc hc1 ω)).labelEffect κ H)
        (ε ω H)) ∧
      TiltedMomentBound law.weightTable
        (fun ω K => ε ω (outsideTable (law.hidden ω) y₀ K)) δ u

/-- Equation (H3), multiplied by 4b² to use the unnormalized diagonal cross term. -/
theorem sharpDiagX (L : Circuit X Y (Fin d) B t) (D : Circuit X Y (Fin d) B b)
    (κ : B) (init : B → Fin d → ℂ) (hi : ∑ k, mass (init k) ≤ 1)
    (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c < 1) (hscale : δ*(1+c) ≤ 1-c)
    (hβ : 0 < β) (moment : D.LabelMomentBound κ δ c u) :
    L.diagX D κ init ≤ 4*(b:ℝ)^2*(c^(2*b))⁻¹/δ *
      (Real.log d/β + 2*((Real.exp β-1)/β)*δ*t*u) := by
  obtain ⟨law⟩ := PhaseMask.finite_law b hc.le hc1 hδ.le hscale
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let P (ω : law.Table X) := D.filtered (law.sector ω) (law.contract hc.le hc1.le ω)
  let A (ω : law.Table X) (K : Database X Y) := (P ω).labelMap κ (outsideTable (law.hidden ω) y₀ K)
  let F (ω : law.Table X) (K : Database X Y) := (P ω).labelEffect κ (outsideTable (law.hidden ω) y₀ K)
  obtain ⟨ε,he,avg,tilt⟩ := moment law hc.le hc1.le y₀
  apply (law.sharpMaskAverage L D κ init y₀ hb hδ hc hc1.le).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sharpHiddenReadout L init hi law.weightTable (law.nonneg_table hδ.le) law.sum_table
    law.hidden δ hδ.le (fun j => by simpa only [FiniteLaw.mem_hidden] using law.marginal j)
    A F (fun ω j hj K a => by dsimp [A]; rw [outsideTable_update _ _ _ hj])
    (fun ω j hj K a => by dsimp [F]; rw [outsideTable_update _ _ _ hj])
    (fun ω K y v => (P ω).labelEffect_quad κ _ y v)
    (fun ω K => (P ω).labelEffect_nonneg κ _) (fun ω K => (P ω).labelEffect_le_one κ _) hβ
    (fun ω K => ε ω (outsideTable (law.hidden ω) y₀ K)) (fun ω K => he ω _)
    (fun ω K j hj a => by rw [outsideTable_update _ _ _ hj]) (fun ω K => avg ω _) tilt

omit [Nonempty (Fin d)] [Nonempty Y] in
/-- Any valid second-moment majorant can be made local to the revealed
cells by minimizing it over tables with the same physical label test. -/
theorem LabelMomentBound.of_raw {D : Circuit X Y (Fin d) B b} {κ : B} (hδ : 0 ≤ δ)
    (raw : ∀ (law : FiniteLaw b δ c) (hc : 0 ≤ c) (hc1 : c ≤ 1),
      ∃ ε : law.Table X → (X → Y) → ℝ, (∀ ω H, 0 ≤ ε ω H) ∧
        (∀ ω H, TestMoment ((D.filtered (law.sector ω) (law.contract hc hc1 ω)).labelEffect κ H)
          (ε ω H)) ∧
        ∀ q : law.Table X → (X → Y) → ℝ, (∀ ω H, 0 ≤ q ω H) → (∀ ω H, q ω H ≤ 1) →
          (∑ ω, law.weightTable ω * (𝔼 H, q ω H)) ≤ δ →
          (∑ ω, law.weightTable ω * (𝔼 H, q ω H * ε ω H)) ≤ δ*u) :
    D.LabelMomentBound κ δ c u := by
  intro law hc hc1 y₀
  obtain ⟨ε,hn,ht,hq⟩ := raw law hc hc1
  let P (ω : law.Table X) := D.filtered (law.sector ω) (law.contract hc hc1 ω)
  let fib (ω : law.Table X) (G : X → Y) := univ.filter fun H =>
    (P ω).labelMap κ H = (P ω).labelMap κ G
  have exists_min (ω : law.Table X) (G : X → Y) :
      ∃ H ∈ fib ω G, ∀ H' ∈ fib ω G, ε ω H ≤ ε ω H' :=
    Finset.exists_min_image (fib ω G) (ε ω) ⟨G,by simp [fib]⟩
  choose pick hp hm using exists_min
  refine ⟨fun ω G => ε ω (pick ω G), fun ω G => hn ω _, ?_, ?_⟩
  · intro ω G
    have he := (mem_filter.mp (hp ω G)).2
    have he' : (P ω).labelEffect κ (pick ω G) = (P ω).labelEffect κ G := by
      funext y
      simp only [labelEffect, he]
    change TestMoment ((P ω).labelEffect κ G) _
    rw [← he']
    exact ht _ _
  · intro q h₀ h₁ hav
    apply le_trans _ (hq q h₀ h₁ hav)
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (expect_le_expect ?_)
      (law.nonneg_table hδ ω)
    intro H _
    apply mul_le_mul_of_nonneg_left _ (h₀ ω H)
    apply hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext y
    exact (D.filtered_labelMap_outside (law.sector ω) (law.contract hc hc1 ω) κ
      (law.hidden ω) y₀ (law.hidden_sector ω) H y).symm

end
end Collision.Circuit
