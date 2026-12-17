module

public import Collision.CubeRootKernelPartners
public import Collision.CubeRootDrawFit
import Mathlib.Tactic

/-! # Logarithmic partner fits for the conditional circuit messages

The purification of a conditional message and every resampling have
trace one. The joint correction can therefore be applied on each draw.
The per-draw inequalities use the same logarithmic factor throughout.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {J M : Type} [Fintype J] [Fintype M]
    {ε T H : ℝ}
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

theorem draw_trace (z : Draw N) (U : Table N → Matrix (Row d k b) J ℂ)
    (hu : Purifies L D init P z.1 U) :
    (U z.2.1 * (U z.2.1)ᴴ).trace = 1 ∧
    ∀ i, (changed z U i * (changed z U i)ᴴ).trace = 1 := by
  let : Nonempty (Fin N) := ⟨z.2.2⟩
  have h (G : Table N) : (LocalFit.gram (U G)).trace = 1 := by
    rw [hu]
    exact mixed_trace_one _ (message_trace L D init P) _ _
  exact ⟨h _, fun _ => h _⟩

set_option maxHeartbeats 800000 in
theorem assemble_partner_fit (hT : 0 ≤ T) (hH : partnerConstant N ≤ H)
    (z : Draw N) (U : Table N → Matrix (Row d k b) J ℂ) (hu : Purifies L D init P z.1 U)
    (Y : Fin N → Matrix (Row d k b) M ℂ) (R : Fin N → Matrix J M ℂ)
    (negative : Fin N → Label N b → M → Bool)
    (hr : RightCap R (H * ε⁻¹^2 * (ε^3 * T))) (hc : SingleCap R (H * ε⁻¹^2))
    (h : PartnerFit (sectorAt D P z.1) (U z.2.1) (changed z U) T (partnerConstant N)) :
    ∃ s : ChangeSample ε T H,
      s.recordError = (∑ i, hs (Y i - U z.2.1 * R i)) ∧
      s.tagError = (∑ i, hs (Projectors.P (sectorAt D P z.1) readAddr negative i
        (U z.2.1 * R i))) ∧
      T * s.inputChange ≤ partnerConstant N * drawInfo L D init P z ∧
      s.partnerMass ≤ partnerConstant N * drawInfo L D init P z ∧
      s.partnerError ≤ partnerConstant N * (drawLoss L D init P z + 1) := by
  obtain ⟨X',W,Z,_hx,_hw,hp,hcap,hi,hm,he⟩ := h
  have hv : LeftCap Z (H*T) := fun x => (hcap x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hT) (Resolvent.mass_nonneg _))
  let s := assemble (sectorAt D P z.1) readAddr negative (U z.2.1) X' Y R W Z hr hc hv hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := assemble_costs (sectorAt D P z.1) readAddr negative
    (U z.2.1) X' Y R W Z hr hc hv hp
  obtain ⟨hinfo,hloss⟩ := draw_gram L D init P z U hu
  have hpos : 0 ≤ drawInfo L D init P z := by
    rw [← hinfo]
    exact sum_nonneg fun _ _ => coinInfo_nonneg (gram_pos _) (gram_pos _)
  have h8 := (partnerConstant_bounds (n := N) (Nat.zero_lt_of_lt z.2.2.isLt)).1
  unfold LocalFit.gram at hinfo hloss
  rw [hinfo] at hi hm
  rw [hloss] at he
  exact ⟨s, h₁, h₂,
    (congrArg (T * ·) h₃).le.trans (hi.trans (mul_le_mul_of_nonneg_right h8 hpos)),
    h₄.le.trans (hm.trans (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 8).trans h8) hpos)),
    h₅.le.trans he⟩

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem fits_of_partner_fit {T : ℕ} (hT : (0:ℝ) ≤ T) (hH : partnerConstant N ≤ H)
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
    (h : ∀ a, PartnerFit (sectorAt D P (z a).1) (U a (z a).2.1) (changed (z a) (U a)) T
      (partnerConstant N)) :
    ∃ F : ChangeFamily ε T H, Nonempty (Fits L D init P μ F (partnerConstant N)) := by
  choose S hs using fun a => assemble_partner_fit L D init P hT hH (z a) (U a) (hu a) (Y a)
    (R a) (negative a) (hr a) (hc a) (h a)
  refine ⟨⟨n,w,hw,S⟩, ⟨⟨z,hd,?_,?_,fun a => (hs a).2.2.1,fun a => (hs a).2.2.2.1,
    fun a => (hs a).2.2.2.2⟩⟩⟩
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (w a * ·) (hs a).1)) hr₁
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (w a * ·) (hs a).2.1)) hr₂

set_option maxHeartbeats 1200000 in
/-- The record estimates suffice for a family of fits. The simultaneous
partner estimates follow from the normalization of the purifications. -/
theorem fits_of_records {T : ℕ} (ht : 0 < T) (hn : 1 ≤ N) (hH : partnerConstant N ≤ H)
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
      (negative a) i (U a (z a).2.1 * R a i))) ≤ H * ε^3 / ε) :
    ∃ F : ChangeFamily ε T H, Nonempty (Fits L D init P μ F (partnerConstant N)) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  refine fits_of_partner_fit L D init P ht'.le hH μ w hw z hd U hu Y R negative
    hr hc hr₁ hr₂ fun a => ?_
  obtain ⟨hr',ha⟩ := draw_trace L D init P (z a) (U a) (hu a)
  exact partners _ _ _ hn (by simp) ht' hr' ha

end
end Collision.CubeRoot.Kernel
