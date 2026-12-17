module

public import Collision.CubeRootPhysicalPartners
public import Collision.PairSum
import Mathlib.Tactic

/-! # A mask with an independent auxiliary table

Exchanging the entries of two independent uniform tables on one side of
the mask preserves their joint law. This realizes the visible table and
the independently averaged column table in a single comparison.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ} {r : ℝ} (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)

abbrev TwinSample (N : ℕ) :=
  MaskSample (Fin N) (Fin 1) (Fin (Fintype.card (Table N)))

/-- Keep the mixture and mask bits and use a uniform table as the auxiliary sample. -/
def twinLaw : MaskLaw (Fin N) (Fin 1) (Fin (Fintype.card (Table N))) r where
  pos := μ.pos
  small := μ.small
  mix := μ.mix
  mix_nonneg := μ.mix_nonneg
  mix_sum := μ.mix_sum
  rate := μ.rate
  lower := μ.lower
  upper := μ.upper
  aux _ _ _ := (Fintype.card (Table N) : ℝ)⁻¹
  aux_nonneg := by intros; positivity
  aux_sum := by
    intro i m
    have h : 0 < Fintype.card (Table N) := Fintype.card_pos_iff.mpr ⟨id⟩
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

def auxTable (ω : TwinSample N) := (Fintype.equivFin (Table N)).symm ω.2.2

def twinLeft (ω : TwinSample N) (G : Table N) : Table N :=
  fun i => if ω.2.1 i then auxTable ω i else G i

def twinRight (ω : TwinSample N) (G : Table N) : Table N :=
  fun i => if ω.2.1 i then G i else auxTable ω i

private theorem fin_one_default : (default : Fin 1) = 0 := Subsingleton.elim _ _

theorem twin_weight (ω : TwinSample N) :
    (twinLaw μ).weight ω = μ.weight (ω.1,ω.2.1,0) * (Fintype.card (Table N) : ℝ)⁻¹ := by
  have h : μ.aux ω.1 ω.2.1 0 = 1 := by
    simpa only [Fintype.sum_unique, fin_one_default] using μ.aux_sum ω.1 ω.2.1
  simp only [MaskLaw.weight, h, mul_one]
  rfl

private def tableSwap (m : Fin N → Bool) : Table N × Table N ≃ Table N × Table N :=
  let e (p : Table N × Table N) : Table N × Table N :=
    (fun i => if m i then p.1 i else p.2 i, fun i => if m i then p.2 i else p.1 i)
  have h : Function.Involutive e := by
    rintro ⟨G,H⟩
    ext i <;> cases hm : m i <;> simp [e,hm]
  ⟨e,e,h,h⟩

private theorem table_expect (g : Table N × Table N → ℝ) :
    (𝔼 p, g p) = 𝔼 G, 𝔼 H, g (G,H) := by
  simpa only [univ_product_univ] using expect_product univ univ g

/-- The joint table law at a fixed mask, before taking the mask average. -/
theorem twin_conditional (m : Fin N → Bool) (f : Draw N → Table N → ℝ) :
    (𝔼 a : Fin (Fintype.card (Table N)), 𝔼 G, 𝔼 y,
      f (m,twinLeft (0,m,a) G,y) (twinRight (0,m,a) G)) =
      𝔼 G, 𝔼 y, 𝔼 H, f (m,G,y) H := by
  let g (p : Table N × Table N) := 𝔼 y, f (m,p.1,y) p.2
  calc
    _ = 𝔼 p : Table N × Table N, g (tableSwap m p) := by
      rw [table_expect]
      exact Fintype.expect_equiv (Fintype.equivFin (Table N)).symm _ _ fun _ => rfl
    _ = 𝔼 p, g p := Fintype.expect_equiv (tableSwap m) _ _ fun _ => rfl
    _ = _ := by
      rw [table_expect]
      refine expect_congr rfl fun G _ => ?_
      unfold g
      rw [expect_comm]

theorem twin_mean (f : Draw N → Table N → ℝ) :
    (∑ ω, (twinLaw μ).weight ω * 𝔼 G, 𝔼 y,
      f (ω.2.1,twinLeft ω G,y) (twinRight ω G)) = drawMean μ (fun z => 𝔼 H, f z H) := by
  simp only [drawMean, Fintype.sum_prod_type, Fintype.sum_unique, fin_one_default, twin_weight]
  refine sum_congr rfl fun m _ => ?_
  rw [← twin_conditional m f]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul,
    mul_assoc, ← Finset.mul_sum]

def drawAt (N : ℕ) := (Fintype.equivFin (Draw N)).symm

def drawWeight (i : Fin (Fintype.card (Draw N))) : ℝ :=
  μ.weight (0,(drawAt N i).1,0) * (Fintype.card (Table N) : ℝ)⁻¹ * (N : ℝ)⁻¹

theorem drawWeight_nonneg (i : Fin (Fintype.card (Draw N))) : 0 ≤ drawWeight μ i :=
  mul_nonneg (mul_nonneg (μ.weight_nonneg _) (by positivity)) (by positivity)

theorem drawWeight_mean (f : Draw N → ℝ) :
    (∑ i, drawWeight μ i * f (drawAt N i)) = drawMean μ f := by
  let g (z : Draw N) :=
    μ.weight (0,z.1,0) * (Fintype.card (Table N) : ℝ)⁻¹ * (N : ℝ)⁻¹ * f z
  change (∑ i, g (drawAt N i)) = _
  rw [Equiv.sum_comp]
  simp only [g, drawMean, Fintype.sum_prod_type, Fintype.sum_unique,
    fin_one_default, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]

theorem drawWeight_sum [NeZero N] : ∑ i, drawWeight μ i = 1 := by
  simpa only [drawMean, Fintype.expect_const, mul_one, μ.weight_sum] using
    drawWeight_mean μ (fun _ => 1)

theorem sum_pairs_rev_le {X : Type} [Fintype X] [DecidableEq X]
    (f : X → X → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ p : AddressPair X, f p.left p.right) ≤ ∑ j, ∑ i, f i j :=
  (Query.sum_pairs_le f hf).trans_eq Finset.sum_comm

end
end Collision.CubeRoot
