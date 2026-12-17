module

public import Collision.CubeRootKernelDraw
public import Collision.CubeRootXorInterval
import Mathlib.Tactic

/-! # Reducing the circuit argument to the old records and the physical runs

A record family contains only the first changes. Its physical comparison
condition is a statement about linear combinations of runs. It has no
information terms, no requirement to find partner maps, and no bound on
the probability of solving the collision problem.
-/

@[expose] public section
namespace Collision.CubeRoot
open Matrix Finset Kernel LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b T S : ℕ} {ε H : ℝ}
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))

/-- Data in the old-record estimate, with the uniform label absorbed
into the matrix scaling. The finite sample can carry auxiliary randomness. -/
structure RecordData (T : ℕ) (H : ℝ) where
  n : ℕ
  j : ℕ
  m : ℕ
  w : Fin n → ℝ
  hw : ∀ a, 0 ≤ w a
  z : Fin n → Draw N
  law : ∀ f : Draw N → ℝ, ∑ a, w a * f (z a) =
    ∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, f (ω.2.1,G,y)
  U : Fin n → Table N → Matrix (Row d k b) (Fin j) ℂ
  pure : ∀ a, Purifies L D init P (z a).1 (U a)
  Y : Fin n → Fin N → Matrix (Row d k b) (Fin m) ℂ
  R : Fin n → Fin N → Matrix (Fin j) (Fin m) ℂ
  wrong : Fin n → Fin N → Label N b → Fin m → Bool
  joint : ∀ a, RightCap (R a) (H * ε⁻¹^2 * (ε^3 * T))
  single : ∀ a, SingleCap (R a) (H * ε⁻¹^2)
  records : ∑ a, w a * (∑ i, hs (Y a i - U a (z a).2.1 * R a i)) ≤ H * ε * (ε^3 * T)
  tags : ∑ a, w a * (∑ i, hs (Projectors.P (sectorAt D P (z a).1) readAddr
    (wrong a) i (U a (z a).2.1 * R a i))) ≤ H * ε^3 / ε

namespace RecordData
variable {L D init P μ} (r : RecordData L D init P μ T H)

def Physical : Prop :=
  ∀ (X' : Fin r.n → Matrix (Row d k b) (Fin r.j) ℂ)
    (W : Fin r.n → Fin N → Matrix (Row d k b) (Fin r.j) ℂ),
    (∀ a, ∃ B, X' a = r.U a (r.z a).2.1 * B) →
    (∀ a i, ∃ B, X' a + W a i = changed (r.z a) (r.U a) i * B) →
    ∃ C : Comparison (Fin N) (Fin N) (Fin d) (Fin k) t b (ε^3),
      4 * C.inputCost L D init ≤
        H * b * ∑ a, r.w a * (∑ i, hs (r.Y a i - X' a * r.R a i)) ∧
      2 * (C.cost (C.last D) + C.cost C.initial) ≤
        H * ∑ a, r.w a * (∑ j, ∑ i, hs (W a j * r.R a i)) ∧
      C.cost C.own ≤ H * b * ∑ a, r.w a * (∑ j, ∑ i,
        hs (Projectors.Q (sectorAt D P (r.z a).1) readAddr i (W a j * r.R a i))) ∧
      C.cost C.other ≤ H * b * ∑ a, r.w a * (∑ j, ∑ i,
        hs (Projectors.P (sectorAt D P (r.z a).1) readAddr (r.wrong a) i (W a j * r.R a i)))

set_option maxHeartbeats 2000000 in
/-- Apply the simultaneous correction to every conditional purification.
Both exact right multiplications are retained in order to invoke Physical. -/
theorem fits (ht : 1 ≤ T) (hn : 1 ≤ N) (hH : partnerConstant N ≤ H)
    (phys : r.Physical) :
    ∃ (C : Comparison (Fin N) (Fin N) (Fin d) (Fin k) t b (ε^3))
      (F : ChangeFamily ε T H), Compatible L D init C F ∧
        Nonempty (Fits L D init P μ F (partnerConstant N)) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  let X := fun a => r.U a (r.z a).2.1
  let g := fun a => sectorAt D P (r.z a).1
  have h (a) : PartnerFit (g a) (X a) (changed (r.z a) (r.U a)) T (partnerConstant N) := by
    obtain ⟨hr,ha⟩ := draw_trace L D init P (r.z a) (r.U a) (r.pure a)
    exact partners _ _ _ hn (by simp) ht' hr ha
  unfold PartnerFit at h
  choose X' W Z hx hw hp hz hi hm he using h
  have hv (a) : LeftCap (Z a) (H*T) := fun x => (hz a x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH ht'.le)
      (Resolvent.mass_nonneg _))
  let sample := fun a => assemble (g a) readAddr (r.wrong a) (X a) (X' a) (r.Y a) (r.R a)
    (W a) (Z a) (r.joint a) (r.single a) (hv a) (hp a)
  let F : ChangeFamily ε T H := ⟨r.n,r.w,r.hw,sample⟩
  have costs := fun a => assemble_costs (g a) readAddr (r.wrong a) (X a) (X' a)
    (r.Y a) (r.R a) (W a) (Z a) (r.joint a) (r.single a) (hv a) (hp a)
  dsimp only at costs
  obtain ⟨C,h₁,h₂,h₃,h₄⟩ := phys X' W hx hw
  have hc (a) : (sample a).input = _ := (costs a).2.2.2.2.2.1
  have hd (a) : (sample a).endpoints = _ := (costs a).2.2.2.2.2.2.1
  have ho (a) : (sample a).own = _ := (costs a).2.2.2.2.2.2.2.1
  have hw' (a) : (sample a).other = _ := (costs a).2.2.2.2.2.2.2.2
  have h8 := (partnerConstant_bounds hn).1
  have hgram := fun a => draw_gram L D init P (r.z a) (r.U a) (r.pure a)
  have hpos (a) : 0 ≤ drawInfo L D init P (r.z a) := by
    rw [← (hgram a).1]
    exact sum_nonneg fun _ _ => coinInfo_nonneg (gram_pos _) (gram_pos _)
  refine ⟨C,F,⟨?_,?_,?_,?_⟩,⟨⟨r.z,r.law,?_,?_,?_,?_,?_⟩⟩⟩
  · simpa only [ChangeFamily.input, F, hc] using h₁
  · simpa only [ChangeFamily.endpoints, F, hd] using h₂
  · simpa only [ChangeFamily.own, F, ho] using h₃
  · simpa only [ChangeFamily.other, F, hw'] using h₄
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (r.w a * ·) (costs a).1)) r.records
  · exact le_trans (le_of_eq (sum_congr rfl fun a _ => congrArg (r.w a * ·) (costs a).2.1)) r.tags
  · intro a
    apply (congrArg ((T:ℝ) * ·) (costs a).2.2.1).le.trans
    apply (hi a).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h8 (hpos a))
    exact (congrArg ((8:ℝ) * ·) (hgram a).1).le
  · intro a
    apply (costs a).2.2.2.1.le.trans
    apply (hm a).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 8).trans h8) (hpos a))
    exact (congrArg ((4:ℝ) * ·) (hgram a).1).le
  · intro a
    apply (costs a).2.2.2.2.1.le.trans
    apply (he a).trans_eq
    rw [← (hgram a).2]
    rfl

end RecordData
end
end Collision.CubeRoot
