module

public import Collision.ReturnLift
public import Collision.PartialCompression
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The outside-data effects for the masked correlated block. Each label test is a
contraction, and the norm tail for independent proposals bounds their sum. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset PartialCompression
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator Classical
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]
  [DecidableEq B] {b : ℕ}

/-- Stack the differences for all addresses for one fixed proposed label.
Normalization by twice the block length makes this a contraction. -/
def labelMap (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) :
    Register Q →L[ℂ] Register (X × History B b × Q) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun ⟨i,k⟩ => (↑((2*(b:ℝ))⁻¹) : ℂ) * P.deltaOp κ i y H v k
    map_add' _ _ := by ext ⟨i,k⟩; simp [PiLp.add_apply, mul_add]
    map_smul' _ _ := by ext ⟨i,k⟩; simp [PiLp.smul_apply]; ring }

theorem labelMap_sq (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) (v : Register Q) :
    ‖P.labelMap κ H y v‖^2 = (∑ i, ‖P.deltaOp κ i y H v‖^2) / (4*(b:ℝ)^2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [labelMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (2*(b:ℝ))⁻¹),
    mul_pow, inv_pow, PiLp.norm_sq_eq_of_L2, ← mul_sum, div_eq_inv_mul]
  norm_num

theorem labelMap_sq_le (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) (v : Register Q) :
    ‖P.labelMap κ H y v‖^2 ≤ ‖v‖^2 := by
  rw [labelMap_sq]
  by_cases hb : b = 0
  · simp [hb]
  have hf := P.fixedProposals (seed κ v) H (fun _ => y)
  simp only [changeEnergy, seed_mass] at hf
  rw [div_le_iff₀ (by positivity)]
  simpa only [deltaOp_mass, difference, mul_comm (4*(b:ℝ)^2)] using hf

variable [DecidableEq Q]

/-- Positive matrix representing the physical fixed-label test on the working register. -/
def labelEffect (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) : Matrix Q Q ℂ :=
  (Matrix.toEuclideanCLM (n:=Q) (𝕜:=ℂ)).symm (gram (P.labelMap κ H y))

theorem labelEffect_quad (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) (v : Register Q) :
    ‖P.labelMap κ H y v‖^2 = (inner ℂ ((P.labelEffect κ H y).toEuclideanLin v) v).re := by
  change _ = (inner ℂ ((Matrix.toEuclideanCLM (n:=Q) (𝕜:=ℂ) (P.labelEffect κ H y)) v) v).re
  rw [labelEffect, StarAlgEquiv.apply_symm_apply, gram_quad]

private theorem clm_le {M N : Matrix Q Q ℂ} (h : Matrix.toEuclideanCLM (n:=Q) (𝕜:=ℂ) M ≤ Matrix.toEuclideanCLM (n:=Q) (𝕜:=ℂ) N) : M ≤ N := by
  rw [Matrix.le_iff, ← Matrix.isPositive_toEuclideanLin_iff]
  rw [ContinuousLinearMap.le_def, ← map_sub] at h
  exact h

theorem labelEffect_nonneg (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) :
    0 ≤ P.labelEffect κ H y := by
  apply clm_le
  rw [map_zero, labelEffect, StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

omit [DecidableEq Q] in
private theorem gram_le_of_quad {A : Register Q →L[ℂ] Register Q} (hA : A.IsPositive) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ v, (inner ℂ (A v) v).re ≤ r*‖v‖^2) :
    A ≤ (r:ℂ) • (1 : Register Q →L[ℂ] Register Q) := by
  have hp := (ContinuousLinearMap.isPositive_one (𝕜:=ℂ) (E:=Register Q)).smul_of_nonneg
    (by exact_mod_cast hr : (0:ℂ) ≤ (r:ℂ))
  refine ⟨hp.isSymmetric.sub hA.isSymmetric, fun v => ?_⟩
  change 0 ≤ (inner ℂ (((r:ℂ) • (1 : Register Q →L[ℂ] Register Q) - A) v) v).re
  simp only [sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change 0 ≤ r * RCLike.re (inner ℂ v v) - _
  rw [inner_self_eq_norm_sq]
  linarith only [h v]

theorem labelEffect_le_one (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (y : Y) :
    P.labelEffect κ H y ≤ 1 := by
  apply clm_le
  rw [labelEffect, StarAlgEquiv.apply_symm_apply, map_one]
  simpa using gram_le_of_quad (A:=gram (P.labelMap κ H y))
    (ContinuousLinearMap.isPositive_adjoint_comp_self _) zero_le_one
    (fun v => by simpa only [gram_quad, one_mul] using P.labelMap_sq_le κ H y v)

variable [Fintype Y] [Nonempty Y]

omit [DecidableEq Q] in
private theorem sum_labelMap_sq_le (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (u : ℝ)
    (hu : ‖P.singleEffect κ H‖ / (4*(b:ℝ)^2) ≤ u) (v : Register Q) :
    ∑ y, ‖P.labelMap κ H y v‖^2 ≤ ((Fintype.card Y : ℝ)*u)*‖v‖^2 := by
  let M : ℝ := Fintype.card Y
  have hm : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have e : (∑ y, ‖P.labelMap κ H y v‖^2) =
      M * ((inner ℂ (P.singleEffect κ H v) v).re / (4*(b:ℝ)^2)) := by
    simp only [labelMap_sq, ← sum_div, singleEffect_quadratic, deltaOp_mass,
      Fintype.expect_eq_sum_div_card, M, ← sum_div]
    rw [sum_comm]
    field_simp
  have hquad : (inner ℂ (P.singleEffect κ H v) v).re ≤ ‖P.singleEffect κ H‖ * ‖v‖^2 := calc
    _ ≤ ‖inner ℂ (P.singleEffect κ H v) v‖ := Complex.re_le_norm _
    _ ≤ ‖P.singleEffect κ H v‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [sq, ← mul_assoc]; gcongr; exact (P.singleEffect κ H).le_opNorm v
  rw [e]
  calc
    _ ≤ M * ((‖P.singleEffect κ H‖ * ‖v‖^2)/(4*(b:ℝ)^2)) := by gcongr
    _ = M * ((‖P.singleEffect κ H‖ / (4*(b:ℝ)^2))*‖v‖^2) := by ring
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem sum_labelEffect_le (P : Circuit X Y Q B b) (κ : B) (H : X → Y) (u : ℝ)
    (hu : ‖P.singleEffect κ H‖ / (4*(b:ℝ)^2) ≤ u) :
    ∑ y, P.labelEffect κ H y ≤ ((Fintype.card Y : ℝ)*u) • (1 : Matrix Q Q ℂ) := by
  have hu' : 0 ≤ u := (div_nonneg (norm_nonneg _) (by positivity)).trans hu
  apply clm_le
  rw [← algebraMap_smul ℂ, map_smul, map_one, map_sum]
  simp only [labelEffect, StarAlgEquiv.apply_symm_apply]
  apply gram_le_of_quad (A := ∑ y, gram (P.labelMap κ H y)) (ContinuousLinearMap.isPositive_sum _ fun _ _ =>
    ContinuousLinearMap.isPositive_adjoint_comp_self _) (mul_nonneg (Nat.cast_nonneg _) hu')
  intro v
  simp only [sum_apply, sum_inner, Complex.re_sum, gram_quad]
  exact sum_labelMap_sq_le P κ H u hu v

/-- A fixed completion of the visible database, independent of the hidden cells. -/
def outsideTable (U : Finset X) (y₀ : Y) (D : Database X Y) : X → Y :=
  fun x => if x ∈ U then y₀ else (D x).getD y₀

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem outsideTable_congr (U : Finset X) (y₀ : Y) {D E : Database X Y}
    (h : ∀ x ∉ U, D x = E x) : outsideTable U y₀ D = outsideTable U y₀ E := by
  funext x
  by_cases hx : x ∈ U <;> simp [outsideTable, hx, h]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem outsideTable_update (U : Finset X) (y₀ : Y) (D : Database X Y) {j : X} (hj : j ∈ U)
    (z : Option Y) : outsideTable U y₀ (update D j z) = outsideTable U y₀ D :=
  outsideTable_congr U y₀ (fun x hx => update_of_ne (show x ≠ j from fun h => hx (h.symm ▸ hj)) ..)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Q] [DecidableEq B] in
theorem filtered_run_congr (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (init : B → Q → ℂ) {H G : X → Y} (hag : ∀ j, m (some j) ≠ 0 → H j = G j) :
    (P.filtered m hm).run init H = (P.filtered m hm).run init G := by
  rw [run_filtered, run_filtered]
  induction P with
  | start => rfl
  | step P O K ih =>
    funext ⟨h,t⟩ q
    simp only [PhaseMask.run, ih]
    apply congrArg (fun v => K.map t v q)
    funext k
    cases hk : O.address k with
    | none => simp [hk, Query.perm]
    | some j =>
      by_cases hj : m (some j) = 0
      · simp [hj]
      · simp [hk, Query.perm, hag j hj]

omit [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Q] [DecidableEq B] in
private theorem filtered_change_congr (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (init : B → Q → ℂ) {H G : X → Y} (hag : ∀ j, m (some j) ≠ 0 → H j = G j) (i : X) (y : Y) :
    (P.filtered m hm).run init (update H i y) = (P.filtered m hm).run init (update G i y) := by
  apply P.filtered_run_congr
  intro j hj
  by_cases he : j = i <;> simp [he, hag j hj]

omit [DecidableEq Q] [Fintype Y] [Nonempty Y] in
theorem filtered_labelMap_congr (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (κ : B) {H G : X → Y} (hag : ∀ j, m (some j) ≠ 0 → H j = G j) (y : Y) :
    (P.filtered m hm).labelMap κ H y = (P.filtered m hm).labelMap κ G y := by
  ext v ⟨i,h,k⟩
  simp only [labelMap, deltaOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, runLinear]
  rw [P.filtered_run_congr m hm _ hag, P.filtered_change_congr m hm _ hag]

omit [DecidableEq Q] [Nonempty Y] in
theorem filtered_singleEffect_congr (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (κ : B) {H G : X → Y} (hag : ∀ j, m (some j) ≠ 0 → H j = G j) :
    (P.filtered m hm).singleEffect κ H = (P.filtered m hm).singleEffect κ G := by
  suffices hh : (P.filtered m hm).singleMap κ H = (P.filtered m hm).singleMap κ G by
    simp [singleEffect, hh]
  ext v ⟨i,z,h,k⟩
  simp only [singleMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, runLinear]
  rw [P.filtered_run_congr m hm _ hag, P.filtered_change_congr m hm _ hag]

def outsideGood (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ) (D : Database X Y) : Prop :=
  ‖P.singleEffect κ (outsideTable U y₀ D)‖ / (4*(b:ℝ)^2) ≤ u

/-- On an exceptional outside table, discard the whole test before reading
any hidden labels. -/
def goodLabelMap (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    (D : Database X Y) (y : Y) : Register Q →L[ℂ] Register (X × History B b × Q) :=
  if P.outsideGood κ U y₀ u D then P.labelMap κ (outsideTable U y₀ D) y else 0

def goodLabelEffect (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    (D : Database X Y) (y : Y) : Matrix Q Q ℂ :=
  if P.outsideGood κ U y₀ u D then P.labelEffect κ (outsideTable U y₀ D) y else 0

omit [Nonempty Y] in
theorem goodLabelEffect_quad (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    (D : Database X Y) (y : Y) (v : Register Q) :
    ‖P.goodLabelMap κ U y₀ u D y v‖^2 = (inner ℂ
      (Matrix.toEuclideanCLM (n:=Q) (𝕜:=ℂ) (P.goodLabelEffect κ U y₀ u D y) v) v).re := by
  by_cases h : P.outsideGood κ U y₀ u D
  · simp only [goodLabelEffect, goodLabelMap, h, ite_true]
    rw [labelEffect, StarAlgEquiv.apply_symm_apply, gram_quad]
  · simp [goodLabelMap, goodLabelEffect, h]

omit [Nonempty Y] in
theorem goodLabelEffect_nonneg (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    (D : Database X Y) (y : Y) : 0 ≤ P.goodLabelEffect κ U y₀ u D y := by
  unfold goodLabelEffect; split
  · apply labelEffect_nonneg
  · rfl

omit [Nonempty Y] in
theorem goodLabelEffect_le_one (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    (D : Database X Y) (y : Y) : P.goodLabelEffect κ U y₀ u D y ≤ 1 := by
  unfold goodLabelEffect; split
  · apply labelEffect_le_one
  · exact zero_le_one

theorem sum_goodLabelEffect_le (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y)
    (u : ℝ) (hu : 0 ≤ u) (D : Database X Y) :
    ∑ y, P.goodLabelEffect κ U y₀ u D y ≤ ((Fintype.card Y : ℝ)*u) • (1 : Matrix Q Q ℂ) := by
  by_cases h : P.outsideGood κ U y₀ u D
  · simpa only [goodLabelEffect, h, ite_true] using P.sum_labelEffect_le κ _ u h
  · simp only [goodLabelEffect, h, ite_false, sum_const_zero]
    exact smul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) zero_le_one

omit [DecidableEq Q] in
theorem goodLabelMap_avg_le (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y)
    (u : ℝ) (hu : 0 ≤ u) (D : Database X Y) (v : Register Q) :
    (𝔼 y, ‖P.goodLabelMap κ U y₀ u D y v‖^2) ≤ u*‖v‖^2 := by
  by_cases h : P.outsideGood κ U y₀ u D
  · simp only [goodLabelMap, h, ite_true, Fintype.expect_eq_sum_div_card]
    rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card Y : ℝ))]
    exact (sum_labelMap_sq_le P κ _ u h v).trans_eq (by ring)
  · simp [goodLabelMap, h, mul_nonneg hu (sq_nonneg ‖v‖)]

omit [DecidableEq Q] [Nonempty Y] in
theorem goodLabelMap_update (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    {j : X} (hj : j ∈ U) (D : Database X Y) (a : Option Y) :
    P.goodLabelMap κ U y₀ u (update D j a) = P.goodLabelMap κ U y₀ u D := by
  funext y
  have h := outsideTable_update U y₀ D hj a
  by_cases hs : P.outsideGood κ U y₀ u D
  · have ht : P.outsideGood κ U y₀ u (update D j a) := by simpa only [outsideGood, h] using hs
    simp [goodLabelMap, hs, ht, h]
  · have ht : ¬ P.outsideGood κ U y₀ u (update D j a) := by simpa only [outsideGood, h] using hs
    simp [goodLabelMap, hs, ht]

omit [Nonempty Y] in
theorem goodLabelEffect_update (P : Circuit X Y Q B b) (κ : B) (U : Finset X) (y₀ : Y) (u : ℝ)
    {j : X} (hj : j ∈ U) (D : Database X Y) (a : Option Y) :
    P.goodLabelEffect κ U y₀ u (update D j a) = P.goodLabelEffect κ U y₀ u D := by
  funext y
  have h := outsideTable_update U y₀ D hj a
  by_cases hs : P.outsideGood κ U y₀ u D
  · have ht : P.outsideGood κ U y₀ u (update D j a) := by simpa only [outsideGood, h] using hs
    simp [goodLabelEffect, hs, ht, h]
  · have ht : ¬ P.outsideGood κ U y₀ u (update D j a) := by simpa only [outsideGood, h] using hs
    simp [goodLabelEffect, hs, ht]

omit [DecidableEq Q] [Fintype Y] [Nonempty Y] in
/-- The fixed outside completion agrees with the physical block, including the
test at an address whose label is reprogrammed. -/
theorem filtered_labelMap_outside (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (κ : B) (U : Finset X) (y₀ : Y) (herase : ∀ j ∈ U, m (some j) = 0)
    (H : X → Y) (y : Y) :
    (P.filtered m hm).labelMap κ (outsideTable U y₀ (labelEmbedding X Y H)) y =
      (P.filtered m hm).labelMap κ H y := by
  apply P.filtered_labelMap_congr
  intro j hj
  have hju : j ∉ U := fun hu => hj (herase j hu)
  simp only [outsideTable, hju, ite_false]; rfl

omit [DecidableEq Q] in
theorem outside_bad_tail (P : Circuit X Y Q B b) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (κ : B) (U : Finset X) (y₀ : Y) (herase : ∀ x ∈ U, m (some x) = 0) {n : ℕ}
    (hb : 0 < b) (hn : 0 < n) :
    (𝔼 H, if (P.filtered m hm).outsideGood κ U y₀ (4*(2*n+1)/(b:ℝ)) (labelEmbedding X Y H)
      then (0:ℝ) else 1) ≤ Fintype.card Q / (2:ℝ)^(2*n) := by
  classical
  have hH (H : X → Y) : (P.filtered m hm).singleEffect κ (outsideTable U y₀ (labelEmbedding X Y H))
      = (P.filtered m hm).singleEffect κ H := by
    apply P.filtered_singleEffect_congr
    intro j hj
    have hju : j ∉ U := fun hu => hj (herase j hu)
    simp only [outsideTable, hju, ite_false]; rfl
  simp only [outsideGood, hH]
  convert (P.filtered m hm).normalized_single_tail κ hb hn using 1
  apply expect_congr rfl
  intro H _
  split_ifs <;> grind

end
end Collision.Circuit
