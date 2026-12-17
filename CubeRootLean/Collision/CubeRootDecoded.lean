module

public import Collision.CubeRootDecoder
public import Collision.CubeRootEarly
import Mathlib.Tactic

/-! # Asymptotic bounds from a decoder for the recorded columns

A decoder for each interval supplies the physical correction at every
admissible mask law. Positive success guarantees a branch for the
stopped prefix construction. The time bound supplies the finite range
of the estimate for all sufficiently large oracle sizes.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Asymptotics Filter
noncomputable section

section
variable {N S T : ℕ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)

/-- Decoder hypothesis for every admissible prefix and interval. -/
def HasDecoder : Prop :=
  let b := ⌈√(T:ℝ)⌉₊
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + b →
    ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
      (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
      t + b ≤ T → IsPrefix A.circuit (L.append D) →
      ∀ P : IntervalBasis D, Physical.Decodes L D A.init P ε T

theorem branches_of_success (hs : 0 < collisionSuccess A) : Nonempty (Fin A.branches) := by
  by_contra h
  let : IsEmpty A.Env := ⟨fun e => h ⟨e.2⟩⟩
  have hz (G : Table N) (a : AddressPair (Fin N)) : A.reportProb G a = 0 := by
    simp [Algorithm.reportProb]
  simp [collisionSuccess, success, hz] at hs

theorem early_of_decoder (hn : 2 ≤ N) (ht : 1 ≤ T) (htn : T ≤ N)
    (hs : 0 < collisionSuccess A) (hdec : HasDecoder A) : HasEarly A := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨k₀⟩ := branches_of_success A hs
  have hb : 1 ≤ ⌈√(T:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  intro ε he he' hscale t L D hend hpre P μ
  exact (hdec ε he he' hscale L D hend hpre P).early hn k₀ A.init_mass A.space
    hend hb htn he he' hscale μ

end

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

include hp success

theorem space_tilde_of_decoder {a : ℕ}
    (time : (fun n => (T n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a))
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (decoder : ∀ᶠ n in atTop, HasDecoder (alg n)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 135)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_early alg hp success time xor
  filter_upwards [eventually_ge_atTop 2, eventually_queries alg hp success,
    time_tilde_le_sqrt time, success, decoder] with n hn ht htn hs hdec
  exact early_of_decoder (alg n) hn ht htn.2 (hp.trans_le hs) hdec

theorem tilde_of_decoder (time : TildeTime T)
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (decoder : ∀ᶠ n in atTop, HasDecoder (alg n)) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  exact ⟨⟨26*a + 135, space_tilde_of_decoder alg hp success ha xor decoder⟩,
    query_omega alg hp success⟩

end
end Collision.CubeRoot
