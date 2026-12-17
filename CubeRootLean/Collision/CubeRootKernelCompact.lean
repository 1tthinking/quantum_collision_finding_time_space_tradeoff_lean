module

public import Collision.CubeRootPinching
public import Collision.CubeRootChanges
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # Compactness of the common correction and partner maps

The uniform bounds constrain every matrix entry by testing the maps on
coordinate vectors. Closedness of those bounds in the product topology
then permits a common subsequence for all three maps.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real Filter Topology
noncomputable section

abbrev Corrections (κ I : Type) :=
  Matrix I I ℂ × (κ → Matrix I I ℂ) × (κ → Matrix I I ℂ)

variable {κ I B : Type} [Fintype κ] [Fintype I] [DecidableEq B]

/-- The three components are the common map D, the partner maps J and
the sector-preserving corrections Z. -/
def Caps (s : I → B) (a : ℝ) (p : Corrections κ I) : Prop :=
  (∀ x, mass (p.1ᴴ *ᵥ x) ≤ mass x) ∧
  (∀ k x, mass ((p.2.1 k)ᴴ *ᵥ x) ≤ 2 * mass x) ∧
  (∀ k, pinch s (p.2.2 k) = p.2.2 k) ∧
  LeftCap p.2.2 a

private theorem cont_mass {X : Type} [TopologicalSpace X] {f : X → I → ℂ}
    (hf : Continuous f) : Continuous (fun x => mass (f x)) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i |>.comp hf).norm.pow 2)

theorem isClosed_caps (s : I → B) (a : ℝ) :
    IsClosed {p : Corrections κ I | Caps s a p} := by
  have hj (k : κ) : Continuous (fun p : Corrections κ I => p.2.1 k) :=
    (continuous_apply k).comp continuous_snd.fst
  have hz (k : κ) : Continuous (fun p : Corrections κ I => p.2.2 k) :=
    (continuous_apply k).comp continuous_snd.snd
  simp only [Caps, LeftCap, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun x => ?_) (IsClosed.inter
    (isClosed_iInter fun k => isClosed_iInter fun x => ?_)
    (IsClosed.inter (isClosed_iInter fun k => ?_) (isClosed_iInter fun x => ?_)))
  · exact isClosed_le (cont_mass
      (continuous_fst.matrix_conjTranspose.matrix_mulVec continuous_const)) continuous_const
  · exact isClosed_le (cont_mass
      ((hj k).matrix_conjTranspose.matrix_mulVec continuous_const)) continuous_const
  · refine isClosed_eq (continuous_matrix fun i j => ?_) (hz k)
    by_cases h : s i = s j
    · simpa only [pinch, of_apply, ite_eq_left h] using (hz k).matrix_elem i j
    · simp only [pinch, of_apply, ite_eq_right h]
      exact continuous_const
  · exact isClosed_le (continuous_finsetSum _ fun k _ =>
      cont_mass ((hz k).matrix_mulVec continuous_const)) continuous_const

private theorem entry_sq (A : Matrix I I ℂ) {c : ℝ}
    (h : ∀ x, mass (A *ᵥ x) ≤ c * mass x) (i j : I) :
    ‖A i j‖^2 ≤ c := by
  classical
  have ht : mass (Pi.single j (1 : ℂ)) = 1 := by
    simp [mass, Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have hb := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one, ht, mul_one] at hb
  exact (single_le_sum (f := fun k => ‖A k j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hb

open scoped Matrix.Norms.Elementwise in
theorem isCompact_caps (s : I → B) {a : ℝ} (ha : 0 ≤ a) :
    IsCompact {p : Corrections κ I | Caps s a p} := by
  have hr : 0 ≤ √(a + 2) := sqrt_nonneg _
  refine (isCompact_closedBall (0 : Corrections κ I) (√(a + 2))).of_isClosed_subset
    (isClosed_caps s a) ?_
  intro p hp
  obtain ⟨hd,hj,_,hz⟩ := hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff,
    max_le_iff, Matrix.norm_le_iff hr, pi_norm_le_iff_of_nonneg hr,
    pi_norm_le_iff_of_nonneg hr]
  refine ⟨fun i j => ?_, fun k => (Matrix.norm_le_iff hr).mpr fun i j => ?_,
    fun k => (Matrix.norm_le_iff hr).mpr fun i j => ?_⟩
  · have h := entry_sq p.1ᴴ (c := 1) (by simpa only [one_mul] using hd) j i
    rw [conjTranspose_apply, norm_star] at h
    exact le_sqrt_of_sq_le (h.trans (by linarith))
  · have h := entry_sq (p.2.1 k)ᴴ (hj k) j i
    rw [conjTranspose_apply, norm_star] at h
    exact le_sqrt_of_sq_le (h.trans (by linarith))
  · have h (x : I → ℂ) : mass (p.2.2 k *ᵥ x) ≤ a * mass x := by
      apply le_trans _ (hz x)
      exact single_le_sum (f := fun j => mass (p.2.2 j *ᵥ x))
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)
    exact le_sqrt_of_sq_le ((entry_sq _ h i j).trans (by linarith))

open scoped Matrix.Norms.Elementwise in
/-- Pass any sequentially closed family of estimates to zero, using
one common convergent sequence of corrections for every partner. -/
theorem exists_caps_zero (s : I → B) {a : ℝ} (ha : 0 ≤ a)
    (f : ℝ → Corrections κ I → Prop)
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ p, Caps s a p ∧ f t p)
    (hlim : ∀ (t : ℕ → ℝ) (q : ℕ → Corrections κ I) (p : Corrections κ I),
      (∀ n, t n ∈ Set.Ioo (0 : ℝ) 1) → Tendsto t atTop (𝓝 0) → Tendsto q atTop (𝓝 p) →
      (∀ n, Caps s a (q n)) → Caps s a p → (∀ n, f (t n) (q n)) → f 0 p) :
    ∃ p, Caps s a p ∧ f 0 p := by
  let u := fun n : ℕ => 1 / ((n : ℝ) + 2)
  have hu (n : ℕ) : u n ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold u
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  have first (X : Type) [MetricSpace X] : FirstCountableTopology X := inferInstance
  have : FirstCountableTopology (Corrections κ I) := first (Corrections κ I)
  choose q hq hf using fun n => hex (u n) (hu n)
  obtain ⟨p,hp,φ,hφ,hconv⟩ := (isCompact_caps (κ := κ) s ha).tendsto_subseq hq
  exact ⟨p,hp,hlim (u ∘ φ) (q ∘ φ) p (fun n => hu _) (ht.comp hφ.tendsto_atTop)
    hconv (fun n => hq _) hp (fun n => hf _)⟩

end
end Collision.CubeRoot.Kernel
