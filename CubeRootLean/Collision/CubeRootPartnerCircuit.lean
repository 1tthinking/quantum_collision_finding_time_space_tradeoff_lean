module

public import Collision.CubeRootSimultaneous
public import Collision.CubeRootFits
import Mathlib.Tactic

/-! # Partner comparisons on actual masked circuit states

The conditional input can be any purification of the message.
There is always at least one, given here by its positive square root.
A change of an already hidden address contributes zero information.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix LocalFit Function
open scoped ComplexOrder MatrixOrder BigOperators Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem coin_same (A : Matrix I I ℂ) : coinInfo A A = 0 := by
  simp [coinInfo]

theorem sqrt_gram {A : Matrix I I ℂ} (ha : A.PosSemidef) : gram (CFC.sqrt A) = A := by
  have he : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [gram, he, CFC.sqrt_mul_sqrt_self _ ha.nonneg]

variable {N d k t b : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

abbrev Row (d k b : ℕ) := Option (WorkRow d k b)
abbrev Table (N : ℕ) := Fin N → Fin N

def sectorAt (m : Fin N → Bool) :=
  hiddenSector (fun u : Row d k b => u.bind (workSector D P)) m

def Purifies (m : Fin N → Bool) (U : Table N → Matrix (Row d k b) J ℂ) : Prop :=
  ∀ G, gram (U G) = mixed (message L D init P) m G

theorem exists_purification (hi : ∑ j, mass (init j) ≤ 1) (m : Fin N → Bool) :
    ∃ U : Table N → Matrix (Row d k b) (Row d k b) ℂ, Purifies L D init P m U :=
  ⟨fun G => CFC.sqrt (mixed (message L D init P) m G),
    fun G => sqrt_gram (mixed_pos (message_pos L D init P hi) m G)⟩

variable (z : Draw N) (U : Table N → Matrix (Row d k b) J ℂ)

def changed (i : Fin N) := U (update z.2.1 i z.2.2)

omit [DecidableEq J] in
theorem draw_cost_gram (h : Purifies L D init P z.1 U)
    (f : (Fin N → Bool) → Matrix (Row d k b) (Row d k b) ℂ →
      Matrix (Row d k b) (Row d k b) ℂ → ℝ)
    (hf : ∀ m A, f m A A = 0) :
    (∑ i, f z.1 (gram (U z.2.1)) (gram (changed z U i))) = drawCost L D init P f z := by
  unfold drawCost
  refine sum_congr rfl fun i _ => ?_
  rw [changed, h, h]
  split
  · rename_i hi
    have he : mixed (message L D init P) z.1 (update z.2.1 i z.2.2) =
        mixed (message L D init P) z.1 z.2.1 := by
      apply expect_congr rfl
      intro G _
      apply congrArg (message L D init P)
      funext j
      by_cases hji : j = i
      · simp [hji,hi]
      · simp [update_of_ne hji]
    rw [he, hf]
  · rfl

omit [DecidableEq J] in
theorem draw_gram (h : Purifies L D init P z.1 U) :
    (∑ i, coinInfo (gram (U z.2.1)) (gram (changed z U i))) = drawInfo L D init P z ∧
    (∑ i, coinLoss (sectorAt D P z.1) (gram (U z.2.1)) (gram (changed z U i))) =
      drawLoss L D init P z :=
  ⟨draw_cost_gram L D init P z U h (fun _ => coinInfo) (fun _ => coin_same),
    draw_cost_gram L D init P z U h (fun m => coinLoss (sectorAt D P m))
      (by intros; simp [coinLoss,coin_same])⟩

/-- Separate feasible changes, before imposing the joint operator cap. -/
theorem circuit_partner (h : Purifies L D init P z.1 U) :
    let X := U z.2.1
    let Y := changed z U
    let g := sectorAt D P z.1
    let W := fun i => fullChange X (Y i) * X
    let V := fun i => sectorChange g X (Y i)
    (∀ i, ∃ R : Matrix J J ℂ, X + W i = Y i * R) ∧
    (∀ i, pinch g (V i) = V i) ∧
    (∑ i, hs (W i)) ≤ 36 * drawInfo L D init P z ∧
    (∑ i, hs (W i - V i * X)) ≤ 36 * drawLoss L D init P z := by
  intro X Y g W V
  have hs' (i) := single_partner g X (Y i)
  obtain ⟨he,hf⟩ := draw_gram L D init P z U h
  refine ⟨?_, fun i => (hs' i).1, ?_, ?_⟩
  · intro i
    obtain ⟨R,hr⟩ := (hs' i).2.1
    exact ⟨R * X, by rw [← Matrix.mul_assoc, ← hr, Matrix.add_mul, Matrix.one_mul]⟩
  · rw [← he, mul_sum]
    exact sum_le_sum fun i _ => (hs' i).2.2.1
  · rw [← hf, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [Matrix.sub_mul] using (hs' i).2.2.2

/-- The two estimates for the unattenuated changes hold at a common
bias for the whole circuit, with the same fresh label at every address. -/
theorem circuit_partner_budget [NeZero N] {S T : ℕ}
    (hd : d ≤ 2^S) (hi : ∑ j, mass (init j) ≤ 1)
    (hb : 1 ≤ b) (hend : t+b ≤ T) (htn : T ≤ N)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) (hscale : ε^9*T = (S:ℝ) + b)
    (F : (Fin N → Bool) → Table N → Matrix (Row d k b) J ℂ)
    (hf : ∀ m, Purifies L D init P m (F m)) :
    let W := fun (w : Draw N) (i : Fin N) =>
      fullChange (F w.1 w.2.1) (changed w (F w.1) i) * F w.1 w.2.1
    let V := fun (w : Draw N) (i : Fin N) =>
      sectorChange (sectorAt D P w.1) (F w.1 w.2.1) (changed w (F w.1) i)
    ∃ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
      (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, ∑ i, hs (W (ω.2.1,G,y) i)) ≤
        576 * Real.log (2*N) * ε^6 * T ∧
      (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, ∑ i, hs (W (ω.2.1,G,y) i -
        V (ω.2.1,G,y) i * F ω.2.1 G)) ≤ 1728 * Real.log (2*N) := by
  intro W V
  obtain ⟨μ, h₁, h₂⟩ := circuit_budget L D init P hd hi hb hend htn he he' hscale
  have havg (f g : Draw N → ℝ) (h : ∀ w, f w ≤ 36 * g w) :
      (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, f (ω.2.1,G,y)) ≤
        36 * (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, g (ω.2.1,G,y)) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (μ.weight_nonneg ω)
    simp only [mul_expect]
    exact expect_le_expect fun G _ => expect_le_expect fun y _ => h _
  refine ⟨μ, ?_, ?_⟩
  · apply (havg (fun w => ∑ i, hs (W w i)) (drawInfo L D init P)
      (fun w => (circuit_partner L D init P w _ (hf _)).2.2.1)).trans
    simp only [drawInfo_mean]
    linarith only [h₁]
  · apply (havg (fun w => ∑ i, hs (W w i - V w i * F w.1 w.2.1)) (drawLoss L D init P)
      (fun w => (circuit_partner L D init P w _ (hf _)).2.2.2)).trans
    simp only [drawLoss_mean]
    linarith only [h₂]

end
end Collision.CubeRoot
