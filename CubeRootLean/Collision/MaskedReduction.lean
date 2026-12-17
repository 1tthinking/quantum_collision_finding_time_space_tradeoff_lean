module

public import Collision.MaskedCost

/-! The masked avoiding term after normalizing the physical label changes and
discarding the exceptional outside oracles. The remaining test only sees visible
cells and can be passed directly to the compressed-prefix estimate. -/

@[expose] public section
namespace Collision.PhaseMask.FiniteLaw
open Function Finset Circuit PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B] {b t n : ℕ} {δ c : ℝ} (law : FiniteLaw b δ c)

def hidden (ω : law.Table X) : Finset X := univ.filter fun j => ω j = none

omit [DecidableEq X] in
@[simp] theorem mem_hidden (ω : law.Table X) (j : X) : j ∈ law.hidden ω ↔ ω j = none := by simp [hidden]

omit [DecidableEq X] in
theorem hidden_sector (ω : law.Table X) (j : X) (hj : j ∈ law.hidden ω) :
    law.sector ω (some j) = 0 := by simp [sector, value, (law.mem_hidden ω j).mp hj]

abbrev goodMap (P : Circuit X Y Q B b) (κ : B) (y₀ : Y) (u : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (ω : law.Table X) :=
  (P.filtered (law.sector ω) (law.contract hc hc1 ω)).goodLabelMap κ (law.hidden ω) y₀ u

abbrev goodEffect [DecidableEq Q] (P : Circuit X Y Q B b) (κ : B) (y₀ : Y) (u : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (ω : law.Table X) :=
  (P.filtered (law.sector ω) (law.contract hc hc1 ω)).goodLabelEffect κ (law.hidden ω) y₀ u

private theorem weighted_add_const {I : Type} [Fintype I] (w f : I → ℝ) (hw : ∑ i, w i = 1) (C E : ℝ) :
    (∑ i, w i * (C*(f i+E))) = C*((∑ i, w i*f i)+E) := by
  calc
    _ = C*∑ i, (w i*f i + w i*E) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hw, one_mul]

/-- The normalized hidden-label readout on the actual incoming prefix differences. -/
def goodEnergy (L : Circuit X Y Q B t) (P : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (y₀ : Y) (u : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (ω : law.Table X) : ℝ :=
  ∑ j ∈ law.hidden ω, 𝔼 H, 𝔼 a, ∑ h,
    ‖law.goodMap P κ y₀ u hc hc1 ω (labelEmbedding X Y H) (H j) (L.prefixDelta init H j a h)‖^2

theorem avoiding_good (L : Circuit X Y Q B t) (P : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hmass : ∑ k, mass (init k) ≤ 1) (y₀ : Y)
    (hb : 0 < b) (hn : 0 < n) (hδ : 0 < δ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hcb : (1/2:ℝ) ≤ c^b) :
    L.crossEnergy init (fun p => (P.avoid p.left).deltaOp κ p.right) ≤
    (4/δ)*(4*(b:ℝ)^2) *
      ((∑ ω : law.Table X, law.weightTable ω * law.goodEnergy L P κ init y₀ (4*(2*n+1)/(b:ℝ)) hc hc1 ω) +
        4*(Fintype.card X:ℝ)*((Fintype.card Q:ℝ)/(2:ℝ)^(2*n))) := by
  let u : ℝ := 4*(2*n+1)/(b:ℝ)
  let ε : ℝ := (Fintype.card Q:ℝ)/(2:ℝ)^(2*n)
  let D (ω : law.Table X) := P.filtered (law.sector ω) (law.contract hc hc1 ω)
  let cost (ω : law.Table X) := ∑ p : AddressPair X, if ω p.left = none then
    𝔼 H, 𝔼 a, ∑ h, ‖(D ω).deltaOp κ p.right (H p.left) H (L.prefixDelta init H p.left a h)‖^2 else 0
  have point (ω : law.Table X) : cost ω ≤
      (4*(b:ℝ)^2)*(law.goodEnergy L P κ init y₀ u hc hc1 ω + 4*(Fintype.card X:ℝ)*ε) := by
    have row := L.masked_pairs_to_rows (D ω) κ init (law.hidden ω) hb
    simp only [mem_hidden] at row
    apply row.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let A (H : X → Y) := law.goodMap P κ y₀ u hc hc1 ω (labelEmbedding X Y H)
    let good (H : X → Y) := (D ω).outsideGood κ (law.hidden ω) y₀ u (labelEmbedding X Y H)
    apply L.split_bad_oracles (D ω) κ init hmass (law.hidden ω) good A (ε := ε)
    · intro H hg y
      simp only [A, goodMap, goodLabelMap]
      rw [ite_eq_left (show (D ω).outsideGood κ (law.hidden ω) y₀ u (labelEmbedding X Y H) from hg)]
      exact P.filtered_labelMap_outside (law.sector ω) (law.contract hc hc1 ω) κ
        (law.hidden ω) y₀ (law.hidden_sector ω) H y
    · exact P.outside_bad_tail (law.sector ω) (law.contract hc hc1 ω) κ
        (law.hidden ω) y₀ (law.hidden_sector ω) hb hn
  apply (law.avoiding_average L P κ init hδ hc hc1 hcb).trans
  change (4/δ)*(∑ ω, law.weightTable ω*cost ω) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ ω, law.weightTable ω*((4*(b:ℝ)^2)*
      (law.goodEnergy L P κ init y₀ u hc hc1 ω + 4*(Fintype.card X:ℝ)*ε)) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (point ω) (law.nonneg_table hδ.le ω)
    _ = _ := weighted_add_const law.weightTable (law.goodEnergy L P κ init y₀ u hc hc1) law.sum_table _ _

end
end Collision.PhaseMask.FiniteLaw
