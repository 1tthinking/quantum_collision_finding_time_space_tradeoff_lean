module

public import Collision.CrossEstimate

/-! # Theorem 1.1 — collision and claw finding with bounded space

Write `τ = T + 1`. The two terms inside `successBound` are the query-only bound
`τ³` and the time–space bound `τ^(8/3) (S+1)^(2/3)`. Take their minimum,
multiply by `C/M`, and cap the result at one.
-/

@[expose] public section
namespace Collision
open scoped BigOperators

/-- Collision success averaged over a uniform `H : Fin N → Fin M`. An algorithm
reports two distinct inputs. It succeeds when their oracle values are equal. -/
noncomputable def collisionSuccess {N M T S : ℕ}
    (A : Algorithm (Fin N) (Fin M) (AddressPair (Fin N)) T S) : ℝ :=
  success id A.reportProb

/-- Claw success averaged over two independently uniform functions `F` and `G`.
The algorithm can query their tagged union in coherent superposition. -/
noncomputable def clawSuccess {L U M T S : ℕ}
    (A : Algorithm (Fin L ⊕ Fin U) (Fin M) (Fin L × Fin U) T S) : ℝ :=
  𝔼 F : Fin L → Fin M, 𝔼 G : Fin U → Fin M,
    ∑ r : Fin L × Fin U, if F r.1 = G r.2 then A.reportProb (Sum.elim F G) r else 0

/-- **Theorem 1.1.** One absolute constant works for both problems, all finite
domains, and every nonempty range of size `M`. The algorithm may make at most
`T` oracle queries. Its `S` accessible bits and qubits include the query registers
and any retained measurement outcomes. -/
theorem theorem_1_1 :
    ∃ C : ℝ, 0 < C ∧
      -- For a collision, report distinct i, j with H i = H j for one uniform table H.
      (∀ (N M T S : ℕ) [NeZero M]
        (A : Algorithm (Fin N) (Fin M) (AddressPair (Fin N)) T S),
        collisionSuccess A ≤ successBound C M T S) ∧
      -- For a claw, report x, y with F x = G y for two independent uniform tables.
      -- A single tagged query register gives coherent access to both tables.
      (∀ (L U M T S : ℕ) [NeZero M]
        (A : Algorithm (Fin L ⊕ Fin U) (Fin M) (Fin L × Fin U) T S),
        clawSuccess A ≤ successBound C M T S) := by
  obtain ⟨C, hC, bound⟩ := bound_of_cross_cut 600 crossCutEstimate
  refine ⟨C, hC, ?_, ?_⟩
  · intro N M T S _ A
    simpa only [collisionSuccess, Fintype.card_fin] using bound A id
  · intro L U M T S _ A
    have h := bound A (clawPair (L := Fin L) (R := Fin U))
    unfold success at h
    rw [taggedOracle] at h
    simp only [clawSuccess, clawPair, Fintype.card_fin, Sum.elim_inl, Sum.elim_inr] at h ⊢
    convert h using 1; congr!

end Collision
