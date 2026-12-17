module

public import Collision.CubeRootPartnerCircuit
public import Collision.CubeRootIntervals
import Mathlib.Tactic

/-! # Sign bases inherited by intervals of an XOR algorithm

The slot representation allows a different register numbering, encoding,
and enable bit in each query. The width condition holds for a minimal
binary encoding. The unitary operations and outcome maps are unrestricted.
-/

@[expose] public section
namespace Collision.CubeRoot
open Circuit
noncomputable section

variable {N d k t b T S : ℕ}

def XorSlot (O : Query (Fin N) (Fin N) (Fin d)) : Prop :=
  ∃ w a : ℕ, ∃ (code : Fin N → BitVec w) (enabled : Fin a → Bool)
    (e : (Fin N × BitVec w × Fin a) ≃ Fin d),
      2^w ≤ 2*N ∧ O = (Query.xor code enabled).reindex e

theorem XorSlot.basis {O : Query (Fin N) (Fin N) (Fin d)} (h : XorSlot O) :
    Nonempty (PhaseBasis O (2*N)) := by
  obtain ⟨_,_,code,enabled,e,hw,rfl⟩ := h
  exact ⟨xorBasisFin code enabled e hw⟩

def XorCircuit (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) : Prop :=
  ∀ u, XorSlot (D.queryAt u)

theorem XorCircuit.interval {D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b}
    (h : XorCircuit D) : Nonempty (IntervalBasis D) :=
  ⟨fun u => Classical.choice (h u).basis⟩

theorem XorCircuit.step_iff (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (O : Query (Fin N) (Fin N) (Fin d)) (K : Instrument (Fin d) (Fin d) (Fin k)) :
    XorCircuit (D.step O K) ↔ XorCircuit D ∧ XorSlot O := by
  constructor
  · intro h
    exact ⟨fun u => by simpa using h u.castSucc, by simpa using h (Fin.last b)⟩
  · rintro ⟨h,h'⟩ u
    induction u using Fin.lastCases with
    | last => simpa using h'
    | cast i => simpa using h i

theorem XorCircuit.append_iff (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) :
    XorCircuit (L.append D) ↔ XorCircuit L ∧ XorCircuit D := by
  induction D with
  | start =>
    have h : XorCircuit (Circuit.start : Circuit (Fin N) (Fin N) (Fin d) (Fin k) 0) :=
      fun u => Fin.elim0 u
    rw [Circuit.append,and_iff_left h]
  | step D O K ih =>
    rw [Circuit.append,step_iff,ih,step_iff,and_assoc]

theorem XorCircuit.prefix {P : Circuit (Fin N) (Fin N) (Fin d) (Fin k) T}
    (h : XorCircuit P) {L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t} (hp : IsPrefix P L) :
    XorCircuit L := by
  induction hp with
  | full => exact h
  | cut L D _ ih => exact ((append_iff L D).mp ih).1

theorem xor_interval_basis (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (h : XorCircuit A.circuit)
    (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
    (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b)
    (hp : IsPrefix A.circuit (L.append D)) : Nonempty (IntervalBasis D) :=
  ((XorCircuit.append_iff L D).mp (h.prefix hp)).2.interval

end
end Collision.CubeRoot
