module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite quantum query circuits. The accessible basis includes the address, response
and workspace. Every Kraus index becomes part of an inaccessible history. -/

@[expose] public section

namespace Collision

open scoped BigOperators

noncomputable section

/-- An oracle call preserves its address tag. The `none` sector skips the query. -/
structure Query (X Y Q : Type) where
  address : Q → Option X
  shift : Y → Equiv.Perm Q
  address_shift : ∀ y q, address (shift y q) = address q

namespace Query

variable {X Y Q : Type}

private theorem address_unshift (O : Query X Y Q) (y : Y) (q : Q) :
    O.address ((O.shift y).symm q) = O.address q := by
  simpa using (O.address_shift y ((O.shift y).symm q)).symm

/-- The basis permutation implemented by coherent access to a fixed truth table. -/
def perm (O : Query X Y Q) (H : X → Y) : Equiv.Perm Q where
  toFun q := match O.address q with
    | none => q
    | some x => O.shift (H x) q
  invFun q := match O.address q with
    | none => q
    | some x => (O.shift (H x)).symm q
  left_inv q := by
    cases h : O.address q <;> simp [h, O.address_shift]
  right_inv q := by
    cases h : O.address q <;> simp [h, O.address_unshift]

@[simp] theorem address_perm_symm (O : Query X Y Q) (H : X → Y) (q : Q) :
    O.address ((O.perm H).symm q) = O.address q := by
  cases h : O.address q <;> simp [perm, h, O.address_unshift]

/-- Reprogramming an address has no effect on the other query sectors. -/
theorem perm_update_symm [DecidableEq X] (O : Query X Y Q) (H : X → Y) (i : X) (z : Y)
    (q : Q) (hq : O.address q ≠ some i) :
    (O.perm (Function.update H i z)).symm q = (O.perm H).symm q := by
  cases h : O.address q with
  | none => simp [perm, h]
  | some x =>
    have hx : x ≠ i := fun e => hq (e ▸ h)
    simp [perm, h, Function.update_of_ne hx]

/-- The standard XOR oracle on named address, bit-string response and work registers.
The enable control may be in superposition. Taking `X` to be a sum gives tagged access. -/
def xor {W : Type} {w : ℕ} (code : Y → BitVec w) (enabled : W → Bool) :
    Query X Y (X × BitVec w × W) where
  address q := if enabled q.2.2 then some q.1 else none
  shift y :=
    { toFun := fun (x,z,b) => (x, z ^^^ code y, b)
      invFun := fun (x,z,b) => (x, z ^^^ code y, b)
      left_inv := by rintro ⟨x,z,b⟩; simp [BitVec.xor_assoc]
      right_inv := by rintro ⟨x,z,b⟩; simp [BitVec.xor_assoc] }
  address_shift _ _ := rfl

/-- Express an oracle in another labeling of the same accessible basis. -/
def reindex {Q' : Type} (O : Query X Y Q) (e : Q ≃ Q') : Query X Y Q' where
  address q := O.address (e.symm q)
  shift y := (e.symm.trans (O.shift y)).trans e
  address_shift y q := by simp [O.address_shift]

end Query

/-- Squared norm in the computational basis. -/
def mass {I : Type} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- A finite Kraus family. The trace inequality permits an unreported failure outcome. -/
structure Instrument (I O B : Type) [Fintype I] [Fintype O] [Fintype B] where
  map : B → (I → ℂ) →ₗ[ℂ] (O → ℂ)
  trace_le : ∀ v, ∑ b, mass (map b v) ≤ mass v

/-- A snoc list records exactly the query slots. Each oracle is followed by an
oracle-independent circuit on the accessible register. -/
inductive Circuit (X Y Q B : Type) [Fintype Q] [Fintype B] : ℕ → Type
  | start : Circuit X Y Q B 0
  | step {t : ℕ} (prev : Circuit X Y Q B t)
      (query : Query X Y Q) (afterQuery : Instrument Q Q B) : Circuit X Y Q B (t+1)

/-- Discarded branch indices, including the purifying index of the initial state. -/
def History (B : Type) : ℕ → Type
  | 0 => B
  | n+1 => History B n × B

instance (B : Type) [Fintype B] (n : ℕ) : Fintype (History B n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype B)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (History B n × B))

namespace Circuit

variable {X Y Q B : Type} [Fintype Q] [Fintype B] {t : ℕ}

/-- Amplitudes at a cut, conditioned on the entire history of discarded indices. -/
def run (init : B → Q → ℂ) (H : X → Y) :
    {t : ℕ} → Circuit X Y Q B t → History B t → Q → ℂ
  | _, .start, h => init h
  | _, .step prev O K, (h,b) =>
      K.map b (fun q => run init H prev h ((O.perm H).symm q))

private theorem mass_perm (v : Q → ℂ) (e : Equiv.Perm Q) :
    mass (fun q => v (e.symm q)) = mass v := by
  exact e.symm.sum_comp (fun q => ‖v q‖ ^ 2)

theorem run_mass_le (init : B → Q → ℂ) (H : X → Y) (P : Circuit X Y Q B t) :
    ∑ h, mass (P.run init H h) ≤ ∑ b, mass (init b) := by
  classical
  induction P with
  | start => exact le_rfl
  | @step t prev O K ih =>
    change ∑ h : History B t × B, mass (K.map h.2
      (fun q => prev.run init H h.1 ((O.perm H).symm q))) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ h : History B t, mass (fun q => prev.run init H h ((O.perm H).symm q)) :=
        Finset.sum_le_sum fun h _ => K.trace_le (fun q => prev.run init H h ((O.perm H).symm q))
      _ = ∑ h : History B t, mass (prev.run init H h) :=
        Finset.sum_congr rfl fun h _ => mass_perm (prev.run init H h) (O.perm H)
      _ ≤ _ := ih

end Circuit

/-- A finite quantum algorithm with `T` oracle slots and at most `S` accessible
bits and qubits. Arbitrary mixed preparations are specified by their amplitudes
in an inaccessible purifying register. -/
structure Algorithm (X Y R : Type) [Fintype R] (T S : ℕ) where
  dim : ℕ
  space : dim ≤ 2 ^ S
  address_register : 0 < T → Nonempty (X ↪ Fin dim)
  branches : ℕ
  init : Fin branches → Fin dim → ℂ
  init_mass : ∑ b, mass (init b) ≤ 1
  circuit : Circuit X Y (Fin dim) (Fin branches) T
  readout : Instrument (Fin dim) R (Fin branches)

namespace Algorithm

variable {X Y R : Type} [Fintype R] {T S : ℕ}

/-- The charged address register bounds the number of available addresses. -/
theorem card_le_two_pow (A : Algorithm X Y R T S) [Fintype X] (hT : 0 < T) :
    Fintype.card X ≤ 2 ^ S := by
  obtain ⟨e⟩ := A.address_register hT
  exact (Fintype.card_le_of_embedding e).trans (by simpa using A.space)

/-- All inaccessible indices after the final measurement. -/
abbrev Env (A : Algorithm X Y R T S) := History (Fin A.branches) T × Fin A.branches

/-- Final amplitude of a report and a full inaccessible branch. -/
def amp (A : Algorithm X Y R T S) (H : X → Y) (r : R) (e : A.Env) : ℂ :=
  A.readout.map e.2 (A.circuit.run A.init H e.1) r

/-- Born probability of a reported outcome, marginalizing all discarded registers. -/
def reportProb (A : Algorithm X Y R T S) (H : X → Y) (r : R) : ℝ :=
  ∑ e, ‖A.amp H r e‖ ^ 2

theorem reportProb_nonneg (A : Algorithm X Y R T S) (H : X → Y) (r : R) :
    0 ≤ A.reportProb H r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_reportProb_le_one (A : Algorithm X Y R T S) (H : X → Y) :
    ∑ r, A.reportProb H r ≤ 1 := by
  classical
  unfold reportProb
  rw [Finset.sum_comm]
  change ∑ e : History (Fin A.branches) T × Fin A.branches,
    mass (A.readout.map e.2 (A.circuit.run A.init H e.1)) ≤ 1
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun _ _ => A.readout.trace_le _)).trans
    ((A.circuit.run_mass_le A.init H).trans A.init_mass)

theorem amp_zero (A : Algorithm X Y R 0 S) (H H' : X → Y) (r : R) (e : A.Env) :
    A.amp H r e = A.amp H' r e := by
  rcases A with ⟨d, hd, _, b, init, hi, P, K⟩
  cases P
  rfl

theorem reportProb_zero (A : Algorithm X Y R 0 S) (H H' : X → Y) (r : R) :
    A.reportProb H r = A.reportProb H' r := by
  unfold reportProb
  simp only [A.amp_zero H H' r]

end Algorithm
end
end Collision
