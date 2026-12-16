module

public import Collision.FiniteMask
public import Collision.ReturnOperator

/-! The finite form of the masking identity and Jensen's inequality for the
avoiding block. All averages are finite, including the phase quadrature. -/

@[expose] public section

namespace Collision.PhaseMask.FiniteLaw
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]
  {b : ℕ} {δ c : ℝ} (law : FiniteLaw b δ c)

def pinned (j : X) (ω : law.Table X) : ℝ := if ω j = none then law.weightTable ω else 0

private theorem mono_inc (Z : X → ℂ) (v : X → ℕ) (j : X) :
    mono Z (fun i => v i + if i = j then 1 else 0) = mono Z v * Z j := by
  simp only [mono, pow_add, prod_mul_distrib]
  simp

omit [Fintype Q] in
private theorem commute_gate {Ω : Type} [Fintype Ω] (K : (Q → ℂ) →ₗ[ℂ] (Q → ℂ))
    (w : Ω → ℂ) (f : Ω → Q → ℂ) (q : Q) :
    (∑ ω, w ω * K (f ω) q) = K (fun k => ∑ ω, w ω * f ω k) q := by
  have e : (fun k => ∑ ω, w ω * f ω k) = ∑ ω, w ω • f ω := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

private theorem amplitude {n : ℕ} (P : Circuit X Y Q B n) (j : X) (init : B → Q → ℂ)
    (H : X → Y) (h : History B n) (q : Q) (v : X → ℕ) (hn : n + ∑ i, v i ≤ b) :
    (∑ ω : law.Table X, ((law.pinned j ω : ℂ) * mono (law.value ∘ ω) v) *
      run (c:ℂ) (law.value ∘ ω) init H P h q) =
    ((δ:ℂ) * mono (fun i => if i = j then 0 else (c:ℂ)) v) *
      run (c:ℂ) (fun i => if i = j then 0 else (c:ℂ)) init H P h q := by
  induction P generalizing v q with
  | start =>
    simp only [run, ← sum_mul]
    congr 1
    have hv (i : X) : v i ≤ b := by
      have hi := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    simpa [pinned, apply_ite (fun r : ℝ => (r:ℂ))] using law.pin_moment j v hv
  | @step n P O K ih =>
    obtain ⟨h,k⟩ := h
    simp only [run]
    rw [commute_gate]
    let s : ℂ := (δ:ℂ) * mono (fun i => if i = j then 0 else (c:ℂ)) v
    change _ = (s • (K.map k) _) q
    rw [← map_smul]
    apply congrArg (fun f => K.map k f q)
    funext x
    rw [Pi.smul_apply]
    let q' := (O.perm H).symm x
    cases hx : O.address x with
    | none =>
      simp only [Option.elim_none, smul_eq_mul]
      have e := ih h q' v (by omega)
      simpa [q', s, mul_left_comm, mul_comm, mul_assoc, mul_sum] using congrArg (· * (c:ℂ)) e
    | some i =>
      simp only [Option.elim_some, smul_eq_mul, comp_apply]
      have hv : (∑ k, (v k + if k = i then 1 else 0)) = ∑ k, v k + 1 := by simp [sum_add_distrib]
      have e := ih h q' (fun k => v k + if k = i then 1 else 0) (by rw [hv]; omega)
      simpa [q', s, mono_inc, mul_assoc, comp_apply] using e

/-- A pinned phase average reproduces the block projected away from one address.
The scalar accounts for the pinning probability and the number of query slots. -/
theorem run_average (P : Circuit X Y Q B b) (j : X) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (init : B → Q → ℂ) (H : X → Y) (h : History B b) (q : Q) :
    (∑ ω : law.Table X, (law.pinned j ω : ℂ) *
      (P.filtered (law.sector ω) (law.contract hc hc1 ω)).run init H h q) =
      (δ:ℂ) * (c:ℂ)^b * (P.avoid j).run init H h q := by
  have e := law.amplitude P j init H h q (fun _ => 0) (by simp)
  simp only [mono, pow_zero, prod_const_one, mul_one] at e
  simp_rw [Circuit.avoid, Circuit.run_filtered]
  have s := homogeneous (c:ℂ) 1 (fun i : X => if i=j then 0 else 1) init H P h q
  have eqv : (fun i : X => (c:ℂ) * (if i=j then 0 else 1)) =
      (fun i => if i=j then 0 else (c:ℂ)) := by funext i; split <;> simp_all
  simp only [eqv, mul_one] at s
  simp only [Option.some.injEq, reduceCtorEq, ite_false, sector, Option.elim_some, Option.elim_none]
  simpa [Function.comp_def, s, mul_assoc] using e

end
end Collision.PhaseMask.FiniteLaw
