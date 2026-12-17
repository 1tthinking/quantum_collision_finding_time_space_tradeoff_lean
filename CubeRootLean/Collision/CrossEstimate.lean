module

public import Collision.Reduction
public import Collision.CrossConstant
public import Collision.CrossBound

/-! Proposition 5.1 for the concrete, possibly shortened, block in (4.2). -/

@[expose] public section
namespace Collision
open Finset Circuit
open scoped BigOperators
noncomputable section

/-- Both orientations of the single-change pattern have the same norm. -/
theorem crossCutEstimate : CrossCutEstimate 600 := by
  intro X Y R _ _ _ _ _ T S A
  dsimp only
  intro hN _ b hb _ _ t ht
  let m := 1 + S + Nat.clog 2 (2 * Fintype.card X)
  let s := enlargedSpace (Fintype.card X) S
  have hm : (m:ℝ) = s := by simp [m,s,enlargedSpace]
  let E := A.circuit.atCut (min T (t+b))
  have he : E.1 = min T (t+b) := by
    rw [show E.1 = min (min T (t+b)) T from atCut_length ..]; omega
  obtain ⟨k,L,D,hs⟩ := E.2.split_exists t (by omega)
  have hk : E.1 = t+k := congrArg Sigma.fst hs
  let F (e : (n : ℕ) × Circuit X Y (Fin A.dim) (Fin A.branches) n) := termNorm (e.2.crossTerm A.init t false)
  have hsF : F E = F ⟨t+k,L.append D⟩ := congrArg F hs
  change F E + termNorm (E.2.crossTerm A.init t true) ≤ 600*b*√(b*s+((T:ℝ)+1)*√(s/b))
  rw [cross_symm]
  change F E + F E ≤ _
  rw [hsF]
  by_cases hb₀ : Nonempty (Fin A.branches)
  · obtain ⟨κ⟩ := hb₀
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    obtain ⟨e⟩ := A.address_register (by omega)
    let _ : Nonempty (Fin A.dim) := ⟨e x⟩
    have hd : 0 < A.dim := (e x).isLt.trans_le' (Nat.zero_le _)
    let value := L.crossEnergy A.init (fun p => D.deltaOp κ p.right)
    have parts := cross_bound_parts L D κ A.init A.init_mass (by omega) A.space
    have bd := cross_constant (Fintype.card X) A.dim S k b t T hd A.space (by omega) (by omega) ht.le value parts.1 parts.2
    change √value ≤ 300*b*√(b*(m:ℝ)+((T:ℝ)+1)*√((m:ℝ)/b)) at bd
    rw [hm] at bd
    have sq := cross_resampled L D A.init κ
    have n := Real.sqrt_nonneg (∑ p, 𝔼 H, 𝔼 z, ∑ e', ‖(L.append D).crossTerm A.init t false p H z e'‖^2)
    change 0 ≤ F ⟨t+k,L.append D⟩ at n
    have eq : √value = F ⟨t+k,L.append D⟩ := by rw [show value = (F ⟨t+k,L.append D⟩)^2 from sq.symm, Real.sqrt_sq n]
    rw [eq] at bd
    linarith only [bd]
  · let _ : IsEmpty (History (Fin A.branches) (t+k)) := ⟨fun h => hb₀ ⟨(splitInitial _ _ h).1⟩⟩
    simp only [F,termNorm,univ_eq_empty,sum_empty,Fintype.expect_const,Real.sqrt_zero,add_zero,sum_const_zero]
    positivity

end
end Collision
