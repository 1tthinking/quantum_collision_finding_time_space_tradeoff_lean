module

public import Collision.CubeRootPhysicalSupport
public import Collision.CubeRootDrawFit
import Mathlib.Tactic

/-! # Projecting a physical query error onto selected addresses

Two distinct table values suffice to realize an arbitrary address
selection by a query sector. Consequently the basis change preserves
the selected mass and the wrong-sign identity applies separately to it.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Circuit Real
noncomputable section

variable {N d k b : ℕ} {D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b}

/-- Read a hidden sign label against the reference table. -/
def wrongAt (P : IntervalBasis D) (G : Table N) : Label N b → Bool
  | none => false
  | some (j,u,f,s) => s != (P u).negative f (G j)

variable {Q I J : Type} [Fintype Q] {O : Query (Fin N) (Fin N) Q}
  {f : ℕ} (P : PhaseBasis O f)

private theorem encode_select_false (hN : 2 ≤ N) (σ : Option (Fin N) → Bool)
    (hσ : σ none = false) (v : Q → ℂ) (q : Q) :
    P.encode (fun j => if σ (O.address j) then v j else 0) q =
      if σ (O.address q) then P.encode v q else 0 := by
  let y : Fin N := ⟨0, by omega⟩
  let z : Fin N := ⟨1, by omega⟩
  have hzy : z ≠ y := by simp [z, y]
  let H (i : Fin N) := if σ (some i) then y else z
  have hh (j : Q) : (O.address j).map H = some y ↔ σ (O.address j) = true := by
    cases O.address j with
    | none => simp [hσ]
    | some i => cases hs : σ (some i) <;> simp [H, hs, hzy]
  simpa only [hh] using! P.sector H v q (some y)

theorem PhaseBasis.encode_select (hN : 2 ≤ N) (σ : Option (Fin N) → Bool)
    (v : Q → ℂ) (q : Q) :
    P.encode (fun j => if σ (O.address j) then v j else 0) q =
      if σ (O.address q) then P.encode v q else 0 := by
  cases hs : σ none with
  | false => exact encode_select_false P hN σ hs v q
  | true =>
    let τ := fun i => !(σ i)
    have he : (fun j => if σ (O.address j) then v j else 0) =
        v - fun j => if τ (O.address j) then v j else 0 := by
      funext j
      cases h : σ (O.address j) <;> simp [τ,h]
    rw [he, map_sub, Pi.sub_apply, encode_select_false P hN τ (by simp [τ,hs])]
    cases h : σ (O.address q) <;> simp [τ,h]

/-- A selected address has exactly one tag with the wrong sign. -/
def selectWrong (m : Fin N → Bool) (σ : Option (Fin N) → Bool)
    (a : Option (Fin N)) (s : Fin N → Bool) (y : Option Bool) : Bool :=
  a.any fun j => m j && σ (some j) && (y == some (!(s j)))

variable [Fintype I] [Fintype J]

theorem PhaseBasis.slotError_le (G G' : Table N) (H : I → Table N) (H' : J → Table N)
    (v : I → Q → ℂ) (v' : J → Q → ℂ) (m : Fin N → Bool) (hN : 2 ≤ N)
    (h : ∀ a i, m i = false → H a i = G i)
    (h' : ∀ a i, m i = false → H' a i = G' i)
    (hg : ∀ i, m i = true → G i = G' i)
    (σ : Option (Fin N) → Bool) (l : ℕ) (hl : 0 < l) :
    mass (fun q => if σ (O.address q) then stepError O G G' H H' v v' q else 0) ≤
      12 * (l:ℝ) * ∑ q, ∑ y, ‖if selectWrong m σ (O.address q) (P.sign q ∘ G) y then
        (√(3*(l:ℝ)))⁻¹ • (P.sumTag H' v' q y - P.sumTag H v q y) else 0‖^2 := by
  rw [← P.iso, mass, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [P.encode_select hN σ]
  cases hs : σ (O.address q) with
  | false => simp only [Bool.false_eq_true, ite_false, norm_zero, zero_pow (by decide : 2 ≠ 0)]
             positivity
  | true =>
    rw [ite_eq_left rfl, P.stepError_sq G G' H H' v v' m h h' hg]
    cases ha : O.address q with
    | none => simp only [Option.elim_none]; positivity
    | some i =>
      rw [Option.elim_some]
      cases hm : m i with
      | false => simp only [Bool.false_eq_true, ite_false]; positivity
      | true =>
        rw [ite_eq_left rfl]
        rw [ha] at hs
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (single_le_sum (fun y _ => sq_nonneg _) (mem_univ (some (!(P.sign q (G i))))))
          (by positivity))
        simp only [selectWrong, Option.any_some, hs, hm, Bool.true_and, Function.comp_apply,
          beq_self_eq_true, ite_true, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 3*(l:ℝ))]
        apply le_of_eq
        field_simp
        ring

end
end Collision.CubeRoot
