module

public import Collision.CorrelatedReturn
public import Collision.MaskedReduction
public import Collision.MaskedReadout

/-! Assemble the two alternatives for the energy of a single orientation of the
one-address cross term. The return estimate covers paths revisiting the prefix
address. The strictly avoiding paths are evaluated with the finite phase mask. -/

@[expose] public section
namespace Collision.Circuit
open Finset PhaseMask
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Classical
noncomputable section
variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {b t S d : ℕ} [Nonempty (Fin d)]

theorem cross_bound_parts (L : Circuit X Y (Fin d) B t) (D : Circuit X Y (Fin d) B b)
    (κ : B) (init : B → Fin d → ℂ) (hmass : ∑ k, mass (init k) ≤ 1) (hb : 0 < b) (hd : d ≤ 2^S) :
    let s := 1+S+Nat.clog 2 (2*Fintype.card X)
    let δ : ℝ := 1/(4*b)
    let u : ℝ := 4*(2*(s:ℝ)+1)/b
    let E := L.crossEnergy init (fun p => D.deltaOp κ p.right)
    E ≤ 16*(b:ℝ)^2*t ∧ E ≤ 2*(32768*(b:ℝ)^3*s + (4/δ)*(4*(b:ℝ)^2)*
      (2*(Real.log d + 16*t*δ*√((Real.exp 1-1)*u) + 2*t*δ*u) +
        4*(Fintype.card X:ℝ)*d/(2:ℝ)^(2*s))) := by
  intro s δ u E
  refine ⟨L.crossEnergy_crude D κ init hmass, ?_⟩
  have hs : 0 < s := by dsimp [s]; omega
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let c := (1-δ)/(1+δ)
  obtain ⟨hc,hc1,hscale,hcb⟩ := PhaseMask.parameters b hb
  obtain ⟨law⟩ := PhaseMask.finite_law b hc hc1 hδ.le hscale.le
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let P (ω : law.Table X) := D.filtered (law.sector ω) (law.contract hc hc1.le ω)
  let A := law.goodMap D κ y₀ u hc hc1.le (X:=X)
  let F := law.goodEffect D κ y₀ u hc hc1.le (X:=X)
  have read := HiddenDatabase.maskedReadout L init hmass law.weightTable (law.nonneg_table hδ.le)
    law.sum_table law.hidden δ hδ.le (fun j => by simpa only [FiniteLaw.mem_hidden] using law.marginal j) A F
    (fun ω _ hj D' a => (P ω).goodLabelMap_update κ _ y₀ u hj D' a)
    (fun ω _ hj D' a => (P ω).goodLabelEffect_update κ _ y₀ u hj D' a)
    (fun ω => (P ω).goodLabelEffect_quad κ _ y₀ u)
    (fun ω => (P ω).goodLabelEffect_nonneg κ _ y₀ u)
    (fun ω => (P ω).goodLabelEffect_le_one κ _ y₀ u) u hu
    (fun ω => (P ω).sum_goodLabelEffect_le κ _ y₀ u hu)
  let G := ∑ ω : law.Table X, law.weightTable ω * law.goodEnergy L D κ init y₀ u hc hc1.le ω
  change G ≤ 2*(Real.log d + t*(16*√((Real.exp 1-1)*u)*δ) + 2*t*δ*u) at read
  have ha := law.avoiding_good L D κ init hmass y₀ hb hs hδ hc hc1.le hcb
  simp only [Fintype.card_fin] at ha
  change L.crossEnergy init (fun p => (D.avoid p.left).deltaOp κ p.right) ≤
    (4/δ)*(4*(b:ℝ)^2)*(G + 4*(Fintype.card X:ℝ)*(d/(2:ℝ)^(2*s))) at ha
  have hr := D.correlated_revisit κ L init hmass hb (by simpa only [Fintype.card_fin] using hd)
  have hE := L.crossEnergy_split D init κ
  apply hE.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add hr (ha.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [read, show 4*(Fintype.card X:ℝ)*(d/(2:ℝ)^(2*s)) = 4*(Fintype.card X:ℝ)*d/(2:ℝ)^(2*s) by ring,
    show (t:ℝ)*(16*√((Real.exp 1-1)*u)*δ) = 16*t*δ*√((Real.exp 1-1)*u) by ring]

end
end Collision.Circuit
