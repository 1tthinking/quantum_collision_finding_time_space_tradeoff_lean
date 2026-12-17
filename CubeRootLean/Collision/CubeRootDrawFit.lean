module

public import Collision.CubeRootAssemble
import Mathlib.Tactic

/-! # Fits on the conditional circuit messages

This construction uses a purification of the masked, tagged work
message. The dimensions of the input and output column spaces may
differ. The visible indices include the hidden addresses, whose
information terms vanish.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {J M : Type} [Fintype J] [Fintype M]
    {ε T H : ℝ}
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

abbrev Label (N b : ℕ) := Option (Fin N × Fin b × Fin (2*N) × Bool)
def readAddr (v : Label N b) := v.map Prod.fst

set_option maxHeartbeats 800000 in
theorem assemble_draw (hT : 0 ≤ T) (hH : 1 ≤ H)
    (z : Draw N) (U : Table N → Matrix (Row d k b) J ℂ) (hu : Purifies L D init P z.1 U)
    (Y : Fin N → Matrix (Row d k b) M ℂ) (R : Fin N → Matrix J M ℂ)
    (negative : Fin N → Label N b → M → Bool)
    (hr : RightCap R (H * ε⁻¹^2 * (ε^3 * T))) (hc : SingleCap R (H * ε⁻¹^2))
    (h : PartnerBound (sectorAt D P z.1) (U z.2.1) (changed z U) T (drawLoss L D init P z + 1)) :
    ∃ s : ChangeSample ε T H,
      s.recordError = (∑ i, hs (Y i - U z.2.1 * R i)) ∧
      s.tagError = (∑ i, hs (Projectors.P (sectorAt D P z.1) readAddr negative i
        (U z.2.1 * R i))) ∧
      T * s.inputChange ≤ 144 * drawInfo L D init P z ∧
      s.partnerMass ≤ 144 * drawInfo L D init P z ∧
      s.partnerError ≤ 144 * (drawLoss L D init P z + 1) := by
  obtain ⟨X',W,Z,_hx,_hw,hp,hcap,hi,hm,he⟩ := h
  have hv : LeftCap Z (H*T) := fun x => (hcap x).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hT hH) (Resolvent.mass_nonneg _))
  let s := assemble (sectorAt D P z.1) readAddr negative (U z.2.1) X' Y R W Z hr hc hv hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := assemble_costs (sectorAt D P z.1) readAddr negative
    (U z.2.1) X' Y R W Z hr hc hv hp
  obtain ⟨hinfo,hloss⟩ := draw_gram L D init P z U hu
  rw [hinfo] at hi hm
  rw [hloss] at he
  refine ⟨s, h₁,h₂,?_,?_,?_⟩
  · exact (congrArg (T * ·) h₃).le.trans hi
  · have hn := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Resolvent.mass_nonneg _).trans hm
    exact h₄.le.trans (hm.trans (by linarith only [hn]))
  · have hn := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Resolvent.mass_nonneg _).trans he
    exact h₅.le.trans (he.trans (by linarith only [hn]))

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem fits_of_partner_bound {T : ℕ} (hT : (0:ℝ) ≤ T) (hH : 1 ≤ H)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (z : Fin n → Draw N)
    (hd : ∀ f : Draw N → ℝ, ∑ a, w a * f (z a) =
      ∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, f (ω.2.1,G,y))
    (U : Fin n → Table N → Matrix (Row d k b) J ℂ)
    (hu : ∀ a, Purifies L D init P (z a).1 (U a))
    (Y : Fin n → Fin N → Matrix (Row d k b) M ℂ) (R : Fin n → Fin N → Matrix J M ℂ)
    (negative : Fin n → Fin N → Label N b → M → Bool)
    (hr : ∀ a, RightCap (R a) (H * ε⁻¹^2 * (ε^3 * T)))
    (hc : ∀ a, SingleCap (R a) (H * ε⁻¹^2))
    (hr₁ : ∑ a, w a * (∑ i, hs (Y a i - U a (z a).2.1 * R a i)) ≤ H * ε * (ε^3 * T))
    (hr₂ : ∑ a, w a * (∑ i, hs (Projectors.P (sectorAt D P (z a).1) readAddr
      (negative a) i (U a (z a).2.1 * R a i))) ≤ H * ε^3 / ε)
    (h : ∀ a, PartnerBound (sectorAt D P (z a).1) (U a (z a).2.1) (changed (z a) (U a)) T
      (drawLoss L D init P (z a) + 1)) :
    ∃ F : ChangeFamily ε T H, Nonempty (Fits L D init P μ F 144) := by
  choose S hs using fun a => assemble_draw L D init P hT hH (z a) (U a) (hu a) (Y a)
    (R a) (negative a) (hr a) (hc a) (h a)
  refine ⟨⟨n,w,hw,S⟩, ⟨⟨z,hd,?_,?_,fun a => (hs a).2.2.1,fun a => (hs a).2.2.2.1,
    fun a => (hs a).2.2.2.2⟩⟩⟩
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (w a * ·) (hs a).1)) hr₁
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (w a * ·) (hs a).2.1)) hr₂

end
end Collision.CubeRoot
