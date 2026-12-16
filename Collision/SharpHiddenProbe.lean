module

public import Collision.SharpHiddenSegment
public import Collision.SharpHiddenRefreshScalar
public import Collision.DiagonalDilation
public import Collision.DiagonalBlockProduct
import Mathlib.Tactic

/-! # Scalar tests of a coherently completed query segment

Use the real part of the overlap with the original output as a test.
Its refresh derivative controls every label effect. A symmetrization
then reduces its complex growth to two vector refresh estimates. -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset Circuit
open scoped BigOperators ComplexConjugate
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype Q] [Fintype B]
  {ρ m : ℝ} {b : ℕ}

abbrev Out (B Q : Type) [Fintype B] [Fintype Q] (b : ℕ) :=
  Register (Outcomes (B ⊕ Bool) b × (Q ⊕ Q))

def output (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) : Out B Q b :=
  WithLp.toLp 2 fun e => D.dilated.runSegment (live v) H e.1 e.2

def probe (D : Circuit X Y Q B b) (v : Q → ℂ) (G H : X → Y) : ℝ :=
  (inner ℂ (output D v G) (output D v H)).re

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem output_norm (D : Circuit X Y Q B b) (v : Register Q) (hv : ‖v‖ = 1)
    (G : X → Y) : ‖output D v.ofLp G‖ = 1 := by
  have hn : ‖output D v.ofLp G‖^2 = ‖v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
    exact D.dilated_mass _ _
  rw [hv] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hn

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem probe_self (D : Circuit X Y Q B b) (v : Register Q) (hv : ‖v‖ = 1)
    (G : X → Y) : probe D v.ofLp G G = 1 := by
  simp [probe, inner_self_eq_norm_sq_to_K, output_norm D v hv]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem probe_le (D : Circuit X Y Q B b) (v : Register Q) (hv : ‖v‖ = 1)
    (G H : X → Y) : |probe D v.ofLp G H| ≤ 1 := by
  unfold probe
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  rw [output_norm D v hv, output_norm D v hv, one_mul]

omit [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem probe_change [DecidableEq B] (D : Circuit X Y Q B b) (κ : B)
    (v : Register Q) (hv : ‖v‖ = 1) (G : X → Y) (i : X) (y : Y) :
    ‖D.deltaOp κ i y G v‖^2 ≤
      2*(probe D v.ofLp G G - probe D v.ofLp G (update G i y)) := by
  rw [D.delta_norm_segment]
  apply (D.dilated_change _ _ _).trans
  have he : ‖output D v.ofLp (update G i y) - output D v.ofLp G‖^2 =
      2*(probe D v.ofLp G G - probe D v.ofLp G (update G i y)) := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), output_norm D v hv, output_norm D v hv,
      probe_self D v hv]
    change 1^2 - 2 * probe D v.ofLp G (update G i y) + 1^2 = _
    ring
  rw [← he, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact le_rfl

omit [Nonempty Y] in
theorem probe_deriv [DecidableEq B] (D : Circuit X Y Q B b) (κ : B) (hb : 0 < b)
    (v : Register Q) (hv : ‖v‖ = 1) (G : X → Y)
    (w : Y → ℝ) (hn : ∀ y, 0 ≤ w y) (hw : 0 < 𝔼 y, w y) :
    4*(b:ℝ)^2*(𝔼 y, w y * ‖D.labelMap κ G y v‖^2) ≤
      2*(deriv (fun z => refresh w z (fun H => (probe D v.ofLp G H : ℂ)) G) 0).re := by
  rw [refresh_deriv_re_zero w hw (probe D v.ofLp G), ← expect_sum_comm, mul_expect, mul_expect]
  refine expect_le_expect fun y _ => ?_
  rw [D.labelMap_sq, mul_left_comm, mul_div_cancel₀ _ (by positivity : 4*(b:ℝ)^2 ≠ 0),
    mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (probe_change D κ v hv G i y) (hn y)

def transformed (D : Circuit X Y Q B b) (v : Q → ℂ) (w : Y → ℝ)
    (z : ℂ) (G : X → Y) : Out B Q b :=
  ∑ H, (∏ i, entry w z (G i) (H i)) • output D v H

omit [Nonempty Y] in
theorem transformed_apply (D : Circuit X Y Q B b) (v : Q → ℂ) (w : Y → ℝ)
    (z : ℂ) (G : X → Y) (e : Outcomes (B ⊕ Bool) b × (Q ⊕ Q)) :
    transformed D v w z G e =
      refresh w z (fun H => D.dilated.runSegment (live v) H e.1 e.2) G := by
  simp only [transformed, output, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, refresh]

omit [Nonempty Y] in
theorem symmetrize (D : Circuit X Y Q B b) (v : Q → ℂ) (w : Y → ℝ)
    (z : ℂ) (G : X → Y) :
    refresh w z (fun H => (probe D v G H : ℂ)) G =
      (inner ℂ (output D v G) (transformed D v w z G) +
       conj (inner ℂ (output D v G) (transformed D v w (conj z) G)))/2 := by
  have hc (a y : Y) : conj (entry w (conj z) a y) = entry w z a y := by
    by_cases h : a = y <;> simp [entry, h, ← Complex.exp_conj, -Complex.ofReal_expect]
  simp only [refresh, transformed, inner_sum, inner_smul_right, map_sum, map_mul, map_prod, hc,
    ← sum_add_distrib, Finset.sum_div, probe]
  refine sum_congr rfl fun H _ => ?_
  rw [← mul_add, Complex.add_conj]
  push_cast
  ring

omit [Nonempty Y] in
theorem probe_bound (D : Circuit X Y Q B b) (v : Register Q) (hv : ‖v‖ = 1)
    (w : Y → ℝ) (z : ℂ) (G : X → Y) :
    ‖refresh w z (fun H => (probe D v.ofLp G H : ℂ)) G‖^2 ≤
      (‖transformed D v.ofLp w z G‖^2 + ‖transformed D v.ofLp w (conj z) G‖^2)/2 := by
  rw [symmetrize, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ ((‖transformed D v.ofLp w z G‖ + ‖transformed D v.ofLp w (conj z) G‖)/2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (norm_add_le _ _).trans
      rw [Complex.norm_conj]
      exact add_le_add
        ((norm_inner_le_norm _ _).trans (by rw [output_norm D v hv, one_mul]))
        ((norm_inner_le_norm _ _).trans (by rw [output_norm D v hv, one_mul]))
    _ ≤ _ := by
      nlinarith [sq_nonneg (‖transformed D v.ofLp w z G‖ - ‖transformed D v.ofLp w (conj z) G‖)]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y] in
theorem output_expand [DecidableEq Q] (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    output D v H = ∑ j, v j • output D (Pi.single j 1) H := by
  have he : live v = ∑ j, v j • live (Pi.single j 1) := by
    funext q
    cases q <;> simp [live, Pi.single_apply]
  ext e
  simp only [output, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.toLp_apply]
  change (D.dilated.diagSegMap H e.1 (live v)) e.2 = _
  rw [he, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

omit [Nonempty Y] in
theorem transformed_expand [DecidableEq Q] (D : Circuit X Y Q B b)
    (v : Q → ℂ) (w : Y → ℝ) (z : ℂ) (G : X → Y) :
    transformed D v w z G = ∑ j, v j • transformed D (Pi.single j 1) w z G := by
  simp only [transformed, output_expand D v, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun H _ => smul_comm _ _ _

omit [Nonempty Y] in
theorem transformed_bound [DecidableEq Q] (D : Circuit X Y Q B b)
    (v : Register Q) (hv : ‖v‖ = 1) (w : Y → ℝ) (z : ℂ) (G : X → Y) :
    ‖transformed D v.ofLp w z G‖^2 ≤
      ∑ j, ‖transformed D (Pi.single j 1) w z G‖^2 := by
  rw [transformed_expand D v.ofLp]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_smul]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [← PiLp.norm_sq_eq_of_L2, hv, one_pow, one_mul]

end
end Collision.HiddenLift
