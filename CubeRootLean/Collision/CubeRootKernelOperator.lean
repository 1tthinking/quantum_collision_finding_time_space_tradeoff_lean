module

public import Collision.CubeRootKernelRootMass
public import Collision.CubeRootKernelAverage
import Mathlib.Tactic

/-! # Bounded operators for the common partner approximation

The factors acting on the square roots have norm at most one and
square root of two, respectively. These bounds are uniform as eigenvalues
approach zero and permit taking limits of the factors themselves.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {I κ ι S : Type} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype ι]
  [DecidableEq S] {R : Matrix I I ℂ} {A : κ → Matrix I I ℂ}

omit [DecidableEq I] in
private theorem partner_operator {Q M C U B : Matrix I I ℂ}
    (hu : PartnerRoots Q M C U) (hb : ∀ z, mass (B *ᵥ z) ≤ mass z) :
    ∃ J : Matrix I I ℂ, (∀ z, mass (Jᴴ *ᵥ z) ≤ 2 * mass z) ∧
      Q * J - C * Bᴴ = U * C * Bᴴ := by
  obtain ⟨N, hn, hc⟩ := hu.factor
  refine ⟨N * Bᴴ, ?_, ?_⟩
  · intro z
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec]
    exact (hb _).trans (hc z)
  · have he : Q * N - C = U * C := by
      rw [← hn, ← Matrix.sub_mul, ← hu.change, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.sub_mul, he]

omit [DecidableEq I] in
private theorem hs_flip (P Q : Matrix I I ℂ) : hs (P - Q) = hs (Q - P) := by
  rw [← neg_sub Q P]
  simp only [hs, mass, Matrix.neg_apply, norm_neg]

/-- Window recovery before transferring the result to arbitrary purifications.
Both right factors have uniform bounds independent of the smallest eigenvalue. -/
theorem window_operator (d : I → S) (V : ι → Matrix (κ × I) I ℂ)
    (hv : ∀ a k i j, d i ≠ d j → V a (k,i) j = 0)
    (hR : R.PosDef) (hA : ∀ k, (A k).PosDef) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    {M : Matrix (κ × I) (κ × I) ℂ} (hm : Mᴴ = M)
    {T l : ℝ} (ht : 0 < T) (hl : 1 ≤ l) :
    ∃ g f : ι → (Bool × ι) → ℝ, Mixed x g f ∧
      (∀ i j, pair (g i) (g j) = K (x i) (x j)) ∧
      (∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) ∧
      let C := CFC.sqrt R
      let U := fun k => rootChange R (A k)
      let F := expand f V
      let E := F * C - expand (divided x f) (fun i => M * V i)
      let P := ∑ i, window l (x i) • V i
      let a := (4*l*exp 1)^2
      ∃ (D : Matrix I I ℂ) (J Z : κ → Matrix I I ℂ),
        (∀ z, mass (Dᴴ *ᵥ z) ≤ mass z) ∧
        (∀ k z, mass ((J k)ᴴ *ᵥ z) ≤ 2 * mass z) ∧
        (∀ k, pinch d (Z k) = Z k) ∧ LeftCap Z (a*T) ∧
        let W := fun k => CFC.sqrt (A k) * J k - C * D
        T * hs (C - C * D) ≤ hs (F * C) ∧
        (∑ k, hs (W k)) ≤ 4 * ∑ k, coinInfo R (A k) ∧
        (∑ k, hs (W k - Z k * C)) ≤
          8 * a * hs E + 2 * hs (P * C - Resolvent.stack U * C) := by
  obtain ⟨g,f,h,hg,hf⟩ := mixed_exists x hx
  obtain ⟨u,hu,hb⟩ := window_vector x hx g hg hl
  refine ⟨g,f,h,hg,hf,?_⟩
  intro C U F E P a
  let G := expand g V
  let Q := recovered u G
  let B := (1 + T⁻¹ • (Gᴴ * F))⁻¹
  let Z := fun k => Q k * B
  have hc : Cᴴ = C := (CFC.sqrt_nonneg _).isSelfAdjoint
  have ha : 0 ≤ a := sq_nonneg _
  have havg (z) : ∑ k, mass (Q k *ᵥ z) ≤ a * mass (G *ᵥ z) :=
    (recovered_cap u G z).trans (mul_le_mul_of_nonneg_right hb (Resolvent.mass_nonneg _))
  obtain ⟨hB,hi,hcap,herr⟩ := simultaneous_partners (U := U) (V := Q)
    (F := F) (E := E) ht (h.real_part hx V) rfl (h.commutator hx V hm hc) hc ha havg
  have hd : ∀ z, mass (B *ᵥ z) ≤ mass z := hB.contract
  choose J hJ hW using fun k => partner_operator (rootChange_roots hR (hA k)) hd
  have hz (k) : pinch d (Z k) = Z k := by
    have hp : pinch d (Q k) = Q k := recovered_pinch d V hv g u k
    have hb' : pinch d B = B := hB.pinch_fixed d (expand_pinch d V hv g f)
    unfold Z
    rw [LocalFit.pinch_left d hp, hb']
  refine ⟨Bᴴ, J, Z, by rw [conjTranspose_conjTranspose]; exact hd,
    hJ, hz, hcap, ?_⟩
  intro W
  have hw (k) : W k = U k * C * Bᴴ := hW k
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one] at hi
    exact hi
  · rw [Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [hw]
    have hmul : hs (U k * C * Bᴴ) ≤ 1 * hs (U k * C) := by
      apply Resolvent.hs_right
      intro z
      rw [conjTranspose_conjTranspose, one_mul]
      exact hd z
    rw [one_mul] at hmul
    exact hmul.trans (rootChange_energy hR (hA k))
  · have he : P = Resolvent.stack Q := by
      change P = recover u (expand g V)
      simp only [recover_expand, hu, P]
    rw [he, Resolvent.stack_mul, Resolvent.stack_mul, Resolvent.stack_error]
    refine le_trans (le_of_eq ?_) herr
    refine sum_congr rfl fun k _ => ?_
    rw [hw, hs_flip]

end
end Collision.CubeRoot.Kernel
