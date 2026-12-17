module

public import Collision.CubeRootXorInterval
import Mathlib.Tactic

/-! # Replacing each query by three XOR slots

Two of the three slots carry deterministic Kraus outcomes. The third
applies the given instrument and packs its output for the next slot.
For every fixed oracle and every test function vanishing at zero, the
sum over simulated histories equals the sum over original histories
evaluated on their packed states. This includes all report probabilities.
-/

@[expose] public section
namespace Collision.CubeRoot.Simulation
open Finset Circuit
open scoped BigOperators
noncomputable section

variable {N d m k T S : ℕ} {R : Type} [Fintype R]

local notation:max "V" a:max => (Fin a → ℂ)
local notation:max "Slot" n:max a:max => Query (Fin n) (Fin n) (Fin a)

/-- A deterministic operation padded with zero Kraus operators. -/
def pad (k₀ : Fin k) (A : V m →ₗ[ℂ] V m) (ha : ∀ v, mass (A v) ≤ mass v) :
    Instrument (Fin m) (Fin m) (Fin k) where
  map j := if j = k₀ then A else 0
  trace_le v := by
    rw [sum_eq_single k₀]
    · simpa using ha v
    · intro j _ hj
      simp [hj, mass]
    · simp

/-- The original branch is produced once the logical state is decoded. -/
def finish (P : V d →ₗ[ℂ] V m) (hp : ∀ v, mass (P v) = mass v)
    (C : V m →ₗ[ℂ] V d) (hc : ∀ w, mass (C w) ≤ mass w)
    (K : Instrument (Fin d) (Fin d) (Fin k)) :
    Instrument (Fin m) (Fin m) (Fin k) where
  map j := P.comp ((K.map j).comp C)
  trace_le w := by
    simp only [LinearMap.comp_apply, hp]
    exact (K.trace_le _).trans (hc w)

/-- Apply the original readout to the unpacked state. -/
def measure (U : V m →ₗ[ℂ] V d) (hu : ∀ v, mass (U v) ≤ mass v)
    (K : Instrument (Fin d) R (Fin k)) : Instrument (Fin m) R (Fin k) where
  map j := (K.map j).comp U
  trace_le w := (K.trace_le _).trans (hu w)

private theorem step_sum (L : Circuit (Fin N) (Fin N) (Fin m) (Fin k) T)
    (O : Slot N m) (K : Instrument (Fin m) (Fin m) (Fin k))
    (init : Fin k → V m) (H : Table N) (f : V m → ℝ) :
    (∑ h, f ((L.step O K).run init H h)) =
      ∑ h, ∑ j, f (K.map j (shiftAt O H (L.run init H h))) :=
  Fintype.sum_prod_type (fun p : History (Fin k) T × Fin k =>
    f (K.map p.2 (shiftAt O H (L.run init H p.1))))

private theorem pad_sum (L : Circuit (Fin N) (Fin N) (Fin m) (Fin k) T)
    (O : Slot N m) (k₀ : Fin k) (A : V m →ₗ[ℂ] V m) (ha : ∀ v, mass (A v) ≤ mass v)
    (init : Fin k → V m) (H : Table N) (f : V m → ℝ) (hf : f 0 = 0) :
    (∑ h, f ((L.step O (pad k₀ A ha)).run init H h)) =
      ∑ h, f (A (shiftAt O H (L.run init H h))) := by
  rw [step_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single k₀]
  · simp [pad]
  · intro j _ hj
    simp [pad, hj, hf]
  · simp

def HasGadgets (N : ℕ) (P : V d →ₗ[ℂ] V m) : Prop :=
  ∀ O : Slot N d, ∃ O₁ O₂ O₃ : Slot N m,
    ∃ A B : V m →ₗ[ℂ] V m, ∃ C : V m →ₗ[ℂ] V d,
    XorSlot O₁ ∧ XorSlot O₂ ∧ XorSlot O₃ ∧
    (∀ v, mass (A v) ≤ mass v) ∧ (∀ v, mass (B v) ≤ mass v) ∧
    (∀ v, mass (C v) ≤ mass v) ∧ ∀ v H,
      C (shiftAt O₃ H (B (shiftAt O₂ H (A (shiftAt O₁ H (P v)))))) = shiftAt O H v

section
variable (P : V d →ₗ[ℂ] V m) (hp : ∀ v, mass (P v) = mass v)
  (hgadget : HasGadgets N P)

include hp hgadget

/-- The simulation preserves the mass distribution over all nonzero branches. -/
theorem simulate (k₀ : Fin k) (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) T) :
    ∃ L' : Circuit (Fin N) (Fin N) (Fin m) (Fin k) (3*T), XorCircuit L' ∧
      ∀ (init : Fin k → V d) (H : Table N) (f : V m → ℝ), f 0 = 0 →
        (∑ h, f (L'.run (fun j => P (init j)) H h)) = ∑ h, f (P (L.run init H h)) := by
  induction L with
  | start =>
    exact ⟨.start, fun u => Fin.elim0 u, fun _ _ _ _ => rfl⟩
  | @step t L O K ih =>
    obtain ⟨L',hx,he⟩ := ih
    obtain ⟨O₁,O₂,O₃,A,B,C,h₁,h₂,h₃,ha,hb,hc,hg⟩ := hgadget O
    let K₁ := pad k₀ A ha
    let K₂ := pad k₀ B hb
    let K₃ := finish P hp C hc K
    rw [Nat.mul_succ]
    refine ⟨(((L'.step O₁ K₁).step O₂ K₂).step O₃ K₃), ?_, ?_⟩
    · simp only [XorCircuit.step_iff, hx, h₁, h₂, h₃, and_self]
    intro init H f hf
    have hz (O' : Slot N m) : shiftAt O' H 0 = 0 := rfl
    let g := fun w => ∑ j, f (K₃.map j (shiftAt O₃ H w))
    have hgz : g 0 = 0 := by simp [g, hz, hf]
    let g' := fun w => g (B (shiftAt O₂ H w))
    have hgz' : g' 0 = 0 := by simp [g', hz, hgz]
    let g'' := fun w => g' (A (shiftAt O₁ H w))
    have hgz'' : g'' 0 = 0 := by simp [g'', hz, hgz']
    rw [step_sum, pad_sum _ _ _ _ _ _ _ g hgz, pad_sum _ _ _ _ _ _ _ g' hgz',
      he init H g'' hgz'', step_sum L O K init H (fun v => f (P v))]
    simp only [g'', g', g, K₃, finish, LinearMap.comp_apply, hg]

end

/-- The chosen space bound must cover the expanded register. The
report type and the branch set of every original slot are unchanged. -/
theorem simulate_report {S' : ℕ} (A : Algorithm (Fin N) (Fin N) R T S)
    (k₀ : Fin A.branches) (hd : A.dim ≤ m) (hspace : m ≤ 2^S')
    (P : V A.dim →ₗ[ℂ] V m) (U : V m →ₗ[ℂ] V A.dim)
    (hp : ∀ v, mass (P v) = mass v) (hu : ∀ w, mass (U w) ≤ mass w)
    (hup : ∀ v, U (P v) = v) (hgadget : HasGadgets N P) :
    ∃ A' : Algorithm (Fin N) (Fin N) R (3*T) S',
      XorCircuit A'.circuit ∧ A'.reportProb = A.reportProb := by
  obtain ⟨L,hx,he⟩ := simulate P hp hgadget k₀ A.circuit
  let A' : Algorithm (Fin N) (Fin N) R (3*T) S' := {
    dim := m
    space := hspace
    address_register := by
      intro ht
      obtain ⟨e⟩ := A.address_register (by omega)
      exact ⟨e.trans (Fin.castLEEmb hd)⟩
    branches := A.branches
    init := fun j => P (A.init j)
    init_mass := by simpa only [hp] using A.init_mass
    circuit := L
    readout := measure U hu A.readout }
  refine ⟨A',hx,?_⟩
  funext H r
  let f := fun w => ∑ j, ‖A.readout.map j (U w) r‖^2
  have hf : f 0 = 0 := by simp [f]
  rw [Algorithm.reportProb, Algorithm.reportProb, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ h, f (L.run (fun j => P (A.init j)) H h)) =
    ∑ h, ∑ j, ‖A.readout.map j (A.circuit.run A.init H h) r‖^2
  rw [he A.init H f hf]
  simp only [f, hup]

end
end Collision.CubeRoot.Simulation
