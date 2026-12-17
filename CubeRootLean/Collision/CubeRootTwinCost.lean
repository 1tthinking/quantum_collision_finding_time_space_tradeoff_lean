module

public import Collision.CubeRootTwinMask
public import Collision.CubeRootReadColumns
import Mathlib.Tactic

/-! # Physical comparison costs from decoded columns

When a mask retains a pair, the pointwise physical error is bounded by
the cost of a column. The auxiliary table separates the random draw from
the column index. The column average is then bounded by the matrix mass.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Circuit
open scoped BigOperators Classical
noncomputable section

variable {N d k b t : ℕ} {r c : ℝ} {I α : Type} [Fintype I] [Fintype α]

variable (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)
  (u : RunFamily (Fin N) (Fin N) (Fin d) (Fin k) α 1 (Fintype.card (Table N)) t)
  (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)

/-- One common averaging estimate for arbitrary finite column families. -/
theorem twin_col_bound (Y : Draw N → I → Message N d k t b) (hc : 0 ≤ c) :
    (∑ ω, (twinLaw μ).weight ω * 𝔼 G, 𝔼 y, ∑ i, ∑ h,
      c * mass (col (Y (ω.2.1,twinLeft ω G,y) i) (twinRight ω G) h)) ≤
    c * drawMean μ (fun z => ∑ i, hs (Y z i)) := by
  let f (z : Draw N) (H : Table N) := ∑ i, ∑ h, c * mass (col (Y z i) H h)
  rw [twin_mean μ f, ← drawMean_mul]
  apply drawMean_mono
  intro z
  unfold f
  rw [expect_sum_comm, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [← Finset.mul_sum, ← mul_expect]
  exact mul_le_mul_of_nonneg_left (col_mean _) hc

/-- The same bound applies to both endpoints and both classes of query errors. -/
theorem twin_cost
    (v : PairField (Fin N) (Fin N) (Fin k) t (TwinSample N → I → ℂ))
    (Y : Draw N → Fin N → Fin N → Message N d k t b) (hc : 0 ≤ c)
    (hv : ∀ p G y h ω, ω.2.1 p.left = true → ω.2.1 p.right = false →
      mass (v p G y h ω) ≤
        c * mass (col (Y (ω.2.1,twinLeft ω G,y) p.right p.left) (twinRight ω G) h)) :
    (u.comparison L D init (twinLaw μ)).cost v ≤
      c * drawMean μ (fun z => ∑ j, ∑ i, hs (Y z j i)) := by
  have he := twin_col_bound μ (fun z (p : Fin N × Fin N) => Y z p.1 p.2) hc
  simp only [Fintype.sum_prod_type (α₁ := Fin N) (α₂ := Fin N)] at he
  apply ((u.comparison L D init (twinLaw μ)).cost_le_retained v).trans
  apply le_trans _ he
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((twinLaw μ).weight_nonneg ω)
  rw [← expect_sum_comm]
  refine expect_le_expect fun G _ => ?_
  rw [← expect_sum_comm]
  refine expect_le_expect fun y _ => ?_
  let f (i j : Fin N) := ∑ h, c * mass (col (Y (ω.2.1,twinLeft ω G,y) j i) (twinRight ω G) h)
  apply le_trans _ (sum_pairs_rev_le f (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg hc (Resolvent.mass_nonneg _)))
  refine sum_le_sum fun p _ => sum_le_sum fun h _ => ?_
  split
  · rename_i hp
    exact hv p G y h ω hp.1 hp.2
  · exact mul_nonneg hc (Resolvent.mass_nonneg _)

/-- The replacement input is shared by all partners, so the corresponding
bound requires only the old address and runs over all masks. -/
theorem twin_input_cost (Y : Draw N → Fin N → Message N d k t b) (hc : 0 ≤ c)
    (hv : ∀ ω, (u.comparison L D init (twinLaw μ)).inputSample L D init ω ≤
      𝔼 G, 𝔼 y, ∑ i, ∑ h,
        c * mass (col (Y (ω.2.1,twinLeft ω G,y) i) (twinRight ω G) h)) :
    (u.comparison L D init (twinLaw μ)).inputCost L D init ≤
      c * drawMean μ (fun z => ∑ i, hs (Y z i)) := by
  apply le_trans _ (twin_col_bound μ Y hc)
  exact sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hv ω) ((twinLaw μ).weight_nonneg ω)

end
end Collision.CubeRoot.Physical
