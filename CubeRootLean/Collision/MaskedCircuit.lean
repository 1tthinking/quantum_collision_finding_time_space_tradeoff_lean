module

public import Collision.PhaseMask
public import Collision.Query

/-! Execution of an oracle circuit with a scalar multiplier on every address
sector. Scaling every multiplier scales every history by the same power. -/

@[expose] public section
namespace Collision.PhaseMask
noncomputable section
variable {X Y Q B : Type} [Fintype Q] [Fintype B]

/-- Multiply active address sectors by `Z x` and skipped sectors by `skip` before
performing each oracle-independent Kraus operation. The oracle preserves its sector. -/
def run (skip : ℂ) (Z : X → ℂ) (init : B → Q → ℂ) (H : X → Y) :
    {t : ℕ} → Circuit X Y Q B t → History B t → Q → ℂ
  | _, .start, h => init h
  | _, .step P O K, (h,b) => K.map b fun q =>
      (O.address q).elim skip Z * run skip Z init H P h ((O.perm H).symm q)

/-- Scaling every sector scales a `b`-slot block homogeneously, including skipped slots. -/
theorem homogeneous (a skip : ℂ) (Z : X → ℂ) (init : B → Q → ℂ) (H : X → Y)
    {t : ℕ} (P : Circuit X Y Q B t) (h : History B t) (q : Q) :
    run (a*skip) (fun x => a * Z x) init H P h q = a^t * run skip Z init H P h q := by
  induction P generalizing q with
  | start => simp [run]
  | @step t P O K ih =>
    obtain ⟨h,b⟩ := h
    simp only [run, ih]
    let v := fun k => (O.address k).elim skip Z * run skip Z init H P h ((O.perm H).symm k)
    have eqv : (fun k => (O.address k).elim (a*skip) (fun x => a*Z x) *
        (a^t * run skip Z init H P h ((O.perm H).symm k))) = a^(t+1) • v := by
      funext k
      cases hk : O.address k <;> simp [v, hk, pow_succ, mul_assoc, mul_left_comm, mul_comm]
    rw [eqv, map_smul]; rfl

end
end Collision.PhaseMask
