module

public import Collision.CubeRootSlotError
import Mathlib.Tactic

/-! # Charging physical discrepancies to the weighted tagged tape

The interval length in the row normalization is fixed while the proof
recurses over prefixes. A wrong sign costs four times its unweighted
mass. Removing the common prequery weight costs another factor of 3b.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Circuit Real
noncomputable section

variable {N d k b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)

private abbrev QueryBasis (d : ℕ) := (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)

private def tapeValue (β : Fin b → QueryBasis d) (s : Fin b → Fin d → Fin N → Bool)
    (H : I → Table N) (v : I → Fin d → ℂ) (r : TapeRow Bool (Fin d) (Fin k) b) : ℂ :=
  ∑ a, signTape (Fin N) (Fin d) (Fin k) b β s (D.tape (v a) (H a)) r

private def tapeKeep (s : Fin b → Fin d → Fin N → Bool) (G : Table N)
    (m : Fin N → Bool) (σ : Option (Fin N) → Bool)
    (r : TapeRow Bool (Fin d) (Fin k) b) : Bool :=
  (tapeSlot r).any fun p =>
    selectWrong m σ (D.addressAt p.1 p.2.1) (s p.1 p.2.1 ∘ G) (some p.2.2)

section Step
variable (O : Query (Fin N) (Fin N) (Fin d)) (K : Instrument (Fin d) (Fin d) (Fin k))
    (β : Fin (b+1) → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (s : Fin (b+1) → Fin d → Fin N → Bool)

private theorem tapeValue_prev (H : I → Table N) (v : I → Fin d → ℂ)
    (r : TapeRow Bool (Fin d) (Fin k) b) :
    tapeValue (D.step O K) β s H v (.inl r) =
      tapeValue D (fun t => β t.castSucc) (fun t => s t.castSucc) H v r := rfl

private theorem tapeValue_last (P : PhaseBasis O (2*N))
    (hβ : P.encode = β (Fin.last b)) (hs : P.sign = s (Fin.last b))
    (H : I → Table N) (v : I → Fin d → ℂ)
    (u : Outcomes (Fin k) b) (q : Fin d) (y : Option Bool) :
    tapeValue (D.step O K) β s H v (.inr (u,q,y)) =
      P.sumTag H (fun a => D.runSegment (v a) (H a) u) q y := by
  unfold tapeValue
  rw [P.sumTag_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [D.signTape_last O K β s (v a) (H a) (by rw [← hβ]; exact P.sector (H a)), hβ, hs]

private theorem tapeKeep_prev (G : Table N) (m : Fin N → Bool) (σ : Option (Fin N) → Bool)
    (r : TapeRow Bool (Fin d) (Fin k) b) :
    tapeKeep (D.step O K) s G m σ (.inl r) =
      tapeKeep D (fun t => s t.castSucc) G m σ r := by
  simp only [tapeKeep, tapeSlot]
  cases tapeSlot r <;> simp

private theorem tapeKeep_last (G : Table N) (m : Fin N → Bool) (σ : Option (Fin N) → Bool)
    (u : Outcomes (Fin k) b) (q : Fin d) (y : Option Bool) :
    tapeKeep (D.step O K) s G m σ (.inr (u,q,y)) =
      selectWrong m σ (O.address q) (s (Fin.last b) q ∘ G) y := by
  cases y with
  | none => cases O.address q <;> simp [tapeKeep, tapeSlot, selectWrong]
  | some y => simp [tapeKeep, tapeSlot]

private theorem error_sum (f : ErrorIndex (Fin k) (Fin d) (b+1) → ℝ) :
    (∑ j, f j) = (∑ j : ErrorIndex (Fin k) (Fin d) b, f (.inl j)) +
      ∑ j : Outcomes (Fin k) b × Fin d, f (.inr j) :=
  Fintype.sum_sum_type (fun j : ErrorIndex (Fin k) (Fin d) b ⊕ (Outcomes (Fin k) b × Fin d) => f j)

private theorem tape_sum (f : TapeRow Bool (Fin d) (Fin k) (b+1) → ℝ) :
    (∑ r, f r) = (∑ r : TapeRow Bool (Fin d) (Fin k) b, f (.inl r)) +
      ∑ r : Outcomes (Fin k) b × Fin d × Option Bool, f (.inr r) :=
  Fintype.sum_sum_type (fun r : TapeRow Bool (Fin d) (Fin k) b ⊕
    (Outcomes (Fin k) b × Fin d × Option Bool) => f r)

end Step

private def slotBasis (O : Query (Fin N) (Fin N) (Fin d)) (β : QueryBasis d)
    (s : Fin d → Fin N → Bool) :=
  ∃ E : PhaseBasis O (2*N), E.encode = β ∧ E.sign = s

variable (P : IntervalBasis D) (G G' : Table N) (H : I → Table N) (H' : J → Table N)
    (v : I → Fin d → ℂ) (v' : J → Fin d → ℂ) (m : Fin N → Bool) (hN : 2 ≤ N)
    (h : ∀ a i, m i = false → H a i = G i)
    (h' : ∀ a i, m i = false → H' a i = G' i)
    (hg : ∀ i, m i = true → G i = G' i)

include hN h h' hg in
set_option maxHeartbeats 800000 in
private theorem tape_error (σ : Option (Fin N) → Bool) (l : ℕ) (hl : b ≤ l)
    (β : Fin b → QueryBasis d) (s : Fin b → Fin d → Fin N → Bool)
    (hok : ∀ t, slotBasis (D.queryAt t) (β t) (s t)) :
    mass (fun j => if σ (D.errorAddress j) then D.runError G G' H H' v v' j else 0) ≤
      12 * (l:ℝ) * ∑ r : TapeRow Bool (Fin d) (Fin k) b, ‖if tapeKeep D s G m σ r then
        tapeScale l r • (tapeValue D β s H' v' r - tapeValue D β s H v r) else 0‖^2 := by
  induction D with
  | start =>
    have hempty : IsEmpty (ErrorIndex (Fin k) (Fin d) 0) := inferInstanceAs (IsEmpty Empty)
    rw [mass, Fintype.sum_empty]
    positivity
  | @step n D O K ih =>
    have hold (t : Fin n) : slotBasis (D.queryAt t) (β t.castSucc) (s t.castSucc) := by
      simpa only [queryAt_castSucc] using hok t.castSucc
    have hlast : slotBasis O (β (Fin.last n)) (s (Fin.last n)) := by
      simpa only [queryAt_last] using hok (Fin.last n)
    obtain ⟨P,hβ,hs⟩ := hlast
    rw [mass, error_sum, tape_sum, mul_add]
    apply add_le_add
    · simp only [errorAddress, runError, tapeKeep_prev, tapeValue_prev, tapeScale]
      exact ih (by omega) _ _ hold
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [errorAddress, runError, tapeKeep_last, tapeScale,
        tapeValue_last D O K β s P hβ hs, ← hs]
      exact P.slotError_le G G' H H' (fun a => D.runSegment (v a) (H a) u)
        (fun a => D.runSegment (v' a) (H' a) u) m hN h h' hg σ l (by omega)

private theorem tapeKeep_iff (σ : Option (Fin N) → Bool)
    (r : TapeRow Bool (Fin d) (Fin k) b) :
    tapeKeep D (fun t => (P t).sign) G m σ r = true ↔
      let a := sectorAt D P m (some (.inl r))
      readAddr a ≠ none ∧ σ (readAddr a) = true ∧ wrongAt P G a = true := by
  simp only [tapeKeep, sectorAt, hiddenSector, Option.bind_some, workSector]
  cases ht : tapeSlot r with
  | none => simp [readAddr]
  | some p =>
    rcases p with ⟨t,q,y⟩
    cases ha : D.addressAt t q with
    | none => simp [readAddr, ha, selectWrong]
    | some i =>
      cases hm : m i <;> cases hy : y <;> cases hs : (P t).negative ((P t).frequency q) (G i) <;>
        simp [selectWrong, readAddr, wrongAt, PhaseBasis.sign, ha, hm, hs, Option.filter]

private theorem phaseRows_inl (r : TapeRow Bool (Fin d) (Fin k) b) :
    (∑ a, phaseRows D P (D.trajectory (v a) (H a))) (.inl r) =
      tapeScale b r • tapeValue D (fun t => (P t).encode) (fun t => (P t).sign) H v r := by
  rw [Finset.sum_apply]
  unfold tapeValue
  rw [smul_sum]
  rfl

include hN h h' hg

set_option maxHeartbeats 800000 in
/-- A common estimate for any selected set of addresses. -/
theorem selectedError_le (σ : Option (Fin N) → Bool) :
    let w := (∑ a, phaseRows D P (D.trajectory (v' a) (H' a))) -
      ∑ a, phaseRows D P (D.trajectory (v a) (H a))
    mass (fun j => if σ (D.errorAddress j) then D.runError G G' H H' v v' j else 0) ≤
      12 * (b:ℝ) * ∑ r : WorkRow d k b,
        ‖if readAddr (sectorAt D P m (some r)) ≠ none ∧
            σ (readAddr (sectorAt D P m (some r))) = true ∧
            wrongAt P G (sectorAt D P m (some r)) = true then w r else 0‖^2 := by
  intro w
  apply (tape_error D G G' H H' v v' m hN h h' hg σ b le_rfl (fun t => (P t).encode)
    (fun t => (P t).sign) (fun t => ⟨P t, rfl, rfl⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => sq_nonneg _)
  refine sum_le_sum fun r _ => le_of_eq ?_
  simp only [w, Pi.sub_apply, phaseRows_inl, smul_sub, tapeKeep_iff]

/-- At the retained old address it suffices to charge all tags. -/
theorem ownError_le (i : Fin N) :
    let w := (∑ a, phaseRows D P (D.trajectory (v' a) (H' a))) -
      ∑ a, phaseRows D P (D.trajectory (v a) (H a))
    mass (D.ownError i (D.runError G G' H H' v v')) ≤
      12 * (b:ℝ) * ∑ r : WorkRow d k b,
        ‖if readAddr (sectorAt D P m (some r)) = some i then w r else 0‖^2 := by
  intro w
  have hh := selectedError_le D P G G' H H' v v' m hN h h' hg (fun a => decide (a = some i))
  simp only [decide_eq_true_eq] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun r _ => ?_
  split
  · rename_i hr
    rw [ite_eq_left hr.2.1]
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- Away from that address only the wrong sign in a hidden sector is charged. -/
theorem otherError_le (i : Fin N) :
    let w := (∑ a, phaseRows D P (D.trajectory (v' a) (H' a))) -
      ∑ a, phaseRows D P (D.trajectory (v a) (H a))
    mass (D.otherError i (D.runError G G' H H' v v')) ≤
      12 * (b:ℝ) * ∑ r : WorkRow d k b,
        ‖if readAddr (sectorAt D P m (some r)) ≠ none ∧
            readAddr (sectorAt D P m (some r)) ≠ some i ∧
            wrongAt P G (sectorAt D P m (some r)) = true then w r else 0‖^2 := by
  simpa only [decide_eq_true_eq, ne_eq, ite_not, otherError] using!
    selectedError_le D P G G' H H' v v' m hN h h' hg (fun a => decide (a ≠ some i))

end
end Collision.CubeRoot
