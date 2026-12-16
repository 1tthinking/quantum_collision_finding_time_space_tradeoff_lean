module

public import Collision.TraceMoment
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-! Indicator degree on a finite product is the span of functions depending on at
most a prescribed number of input coordinates. This presentation works for both
vectors and operator-valued functions. -/
@[expose] public section
namespace Collision.Degree

open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y V W U : Type*}

/-- The function is determined by the oracle entries in `s`. -/
def Depends (s : Finset X) (f : (X → Y) → V) : Prop :=
  ∀ H G, (∀ i ∈ s, H i = G i) → f H = f G

variable (X Y V) [AddCommGroup V] [Module ℂ V]

/-- The degree filtration for functions of a truth table, including scalar and
vector-valued indicator polynomials. -/
def atMost (d : ℕ) : Submodule ℂ ((X → Y) → V) :=
  Submodule.span ℂ {f | ∃ s : Finset X, s.card ≤ d ∧ Depends s f}

variable {X Y V} {d d' : ℕ}

theorem of_depends {s : Finset X} {f : (X → Y) → V} (hs : s.card ≤ d)
    (hf : Depends s f) : f ∈ atMost X Y V d :=
  Submodule.subset_span ⟨s,hs,hf⟩

theorem monotone : Monotone (atMost X Y V) := by
  intro d d' h
  apply Submodule.span_mono
  rintro f ⟨s,hs,hf⟩
  exact ⟨s, hs.trans h, hf⟩

theorem constant (v : V) : (fun _ : X → Y => v) ∈ atMost X Y V 0 :=
  of_depends (s := ∅) (by simp) (fun _ _ _ => rfl)

variable [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- Pointwise bilinear operations add degrees. -/
theorem bilinear (B : V →ₗ[ℂ] W →ₗ[ℂ] U) {f : (X → Y) → V} {g : (X → Y) → W}
    (hf : f ∈ atMost X Y V d) (hg : g ∈ atMost X Y W d') :
    (fun H => B (f H) (g H)) ∈ atMost X Y U (d+d') := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, hsf⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, ht, htg⟩ := hg
      apply of_depends ((card_union_le s t).trans (Nat.add_le_add hs ht))
      exact fun H G he => by
        rw [hsf H G (fun i hi => he i (mem_union_left _ hi)),
          htg H G (fun i hi => he i (mem_union_right _ hi))]
    | zero => simp only [Pi.zero_apply, map_zero]; exact (atMost X Y U (d+d')).zero_mem
    | add u v _ _ hu hv => simpa [Pi.add_def] using (atMost X Y U (d+d')).add_mem hu hv
    | smul c u _ h => simpa [Pi.smul_def] using (atMost X Y U (d+d')).smul_mem c h
  | zero => simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply]; exact (atMost X Y U (d+d')).zero_mem
  | add u v _ _ hu hv => simpa [Pi.add_def] using (atMost X Y U (d+d')).add_mem hu hv
  | smul c u _ h => simpa [Pi.smul_def] using (atMost X Y U (d+d')).smul_mem c h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The degree filtration as a subspace of the finite oracle Hilbert space. -/
def hilbert (X Y E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ) :
    Submodule ℂ (TraceMoment.Field (X → Y) E) :=
  (atMost X Y E d).comap (WithLp.linearEquiv 2 ℂ ((X → Y) → E)).toLinearMap

theorem hilbert_mono : Monotone (hilbert X Y E) :=
  fun _ _ h => Submodule.comap_mono (monotone h)

/-- Multiplication by an operator of indicator degree `d₀` raises degree by at most `d₀`. -/
theorem apply_mem [Fintype X] [Fintype Y] [DecidableEq X] [FiniteDimensional ℂ E]
    {K : (X → Y) → E →L[ℂ] E} (hK : K ∈ atMost X Y (E →L[ℂ] E) d')
    {v : TraceMoment.Field (X → Y) E} (hv : v ∈ hilbert X Y E d) :
    TraceMoment.fiberwise K v ∈ hilbert X Y E (d+d') := by
  let B : (E →L[ℂ] E) →ₗ[ℂ] E →ₗ[ℂ] E :=
    { toFun := fun T => T.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Nat.add_comm]
  exact bilinear B hK (show v.ofLp ∈ atMost X Y E d from hv)

end
end Collision.Degree
