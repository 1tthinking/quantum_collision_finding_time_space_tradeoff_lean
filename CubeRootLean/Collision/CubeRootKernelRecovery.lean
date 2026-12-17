module

public import Collision.CubeRootKernelGram
public import Collision.CubeRootDiagonal
import Mathlib.Tactic

/-! # Extracting a common correction from the real features

Contract the real coordinate against the same weight vector for every
partner. This gives the joint operator bound needed by the common inverse.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {β J I ι κ : Type} [Fintype β] [Fintype J] [Fintype I] [Fintype ι] [Fintype κ]

def recover (u : β → ℝ) (A : Matrix (β × J) I ℂ) : Matrix J I ℂ :=
  Matrix.of fun j i => ∑ b, (u b : ℂ) * A (b, j) i

theorem pair_self_nonneg (u : β → ℝ) : 0 ≤ pair u u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [Fintype J] [Fintype I] in
theorem recover_expand (u : β → ℝ) (g : ι → β → ℝ) (V : ι → Matrix J I ℂ) :
    recover u (expand g V) = ∑ i, pair u (g i) • V i := by
  classical
  ext i j
  simp only [recover, expand, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    pair, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

private theorem recover_coord (u : β → ℝ) (v : β → ℂ) :
    ‖∑ b, (u b : ℂ) * v b‖ ^ 2 ≤ pair u u * ∑ b, ‖v b‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simp only [norm_mul, Complex.norm_real]
  simpa only [Real.norm_eq_abs, sq_abs, pair, ← sq] using
    (sum_mul_sq_le_sq_mul_sq univ (fun b => ‖u b‖) (fun b => ‖v b‖))

theorem recover_cap (u : β → ℝ) (A : Matrix (β × J) I ℂ) (z : I → ℂ) :
    mass (recover u A *ᵥ z) ≤ pair u u * mass (A *ᵥ z) := by
  have he (j : J) : (recover u A *ᵥ z) j =
      ∑ b, (u b : ℂ) * (A *ᵥ z) (b,j) := by
    simp only [Matrix.mulVec, dotProduct, recover, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [mass, he, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset β)), Finset.mul_sum]
  exact sum_le_sum fun j _ => recover_coord u (fun b => (A *ᵥ z) (b,j))

def recovered (u : β → ℝ) (A : Matrix (β × (κ × I)) I ℂ) (k : κ) : Matrix I I ℂ :=
  Matrix.of fun i j => recover u A (k,i) j

theorem recovered_cap (u : β → ℝ) (A : Matrix (β × (κ × I)) I ℂ) (z : I → ℂ) :
    ∑ k, mass (recovered u A k *ᵥ z) ≤ pair u u * mass (A *ᵥ z) := by
  rw [← Resolvent.stack_mass]
  exact recover_cap u A z

variable {D : Type} [DecidableEq D] (d : I → D)
  (V : ι → Matrix (κ × I) I ℂ)
  (hv : ∀ a k i j, d i ≠ d j → V a (k,i) j = 0)

include hv in
omit [Fintype I] [Fintype κ] [Fintype β] [DecidableEq D] in
private theorem expand_away (g : ι → β → ℝ) (b : β) (k : κ) (i j : I) (h : d i ≠ d j) :
    expand g V (b,k,i) j = 0 := by
  simp only [expand, Matrix.of_apply, hv _ k i j h, mul_zero, sum_const_zero]

include hv in
theorem expand_pinch (g f : ι → β → ℝ) :
    pinch d ((expand g V)ᴴ * expand f V) = (expand g V)ᴴ * expand f V := by
  ext i j
  by_cases h : d i = d j
  · simp [pinch, h]
  simp only [pinch, Matrix.of_apply, ite_eq_right h, Matrix.mul_apply]
  symm
  refine sum_eq_zero ?_
  rintro ⟨b,k,r⟩ _
  rw [conjTranspose_apply]
  by_cases e : d r = d i
  · rw [expand_away d V hv f b k r j (e ▸ h : d r ≠ d j), mul_zero]
  · rw [expand_away d V hv g b k r i e, star_zero, zero_mul]

include hv in
omit [Fintype I] [Fintype κ] in
theorem recovered_pinch (g : ι → β → ℝ) (u : β → ℝ) (k : κ) :
    pinch d (recovered u (expand g V) k) = recovered u (expand g V) k := by
  ext i j
  by_cases h : d i = d j
  · simp [pinch, h]
  simp only [pinch, recovered, recover, Matrix.of_apply, ite_eq_right h,
    expand_away d V hv g _ k i j h, mul_zero, sum_const_zero]

include hv in
/-- For arbitrary positive ratios and sector-supported coefficients,
construct the two families of real features. Every linear readout gives
a single substitute input for all partners. The error is charged to the
weighted comparison and to the recovered, unweighted comparison. -/
theorem kernel_partner [DecidableEq I] {L W : Type} [Fintype L] [Fintype W]
    {X : Matrix I L ℂ} {Y : κ → Matrix I W ℂ} {U : κ → Matrix I I ℂ}
    (hU : MidpointFamily X Y U) (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    {M : Matrix (κ × I) (κ × I) ℂ} (hm : Mᴴ = M) {T : ℝ} (ht : 0 < T) :
    ∃ g f : ι → (Bool × ι) → ℝ, Mixed x g f ∧
      (∀ i j, pair (g i) (g j) = K (x i) (x j)) ∧
      (∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) ∧
      ∀ u : Bool × ι → ℝ,
      let C := CFC.sqrt (X * Xᴴ)
      let G := expand g V
      let F := expand f V
      let E := F * C - expand (divided x f) (fun i => M * V i)
      let A := recovered u G
      ∃ (X' : Matrix I L ℂ) (R : κ → Matrix I L ℂ) (Z : κ → Matrix I I ℂ),
        (∃ D : Matrix L L ℂ, X' = X * D) ∧
        (∀ k, ∃ D : Matrix W L ℂ, X' + R k = Y k * D) ∧
        (∀ k, pinch d (Z k) = Z k) ∧ LeftCap Z (pair u u * T) ∧
        T * hs (X - X') ≤ hs (F * C) ∧
        (∑ k, hs (R k)) ≤ 4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
        (∑ k, hs (R k - Z k * X)) ≤
          8 * pair u u * hs E + 2 * ∑ k, hs (A k * C - U k * C) := by
  obtain ⟨g,f,h,hg,hf⟩ := mixed_exists x hx
  refine ⟨g,f,h,hg,hf,?_⟩
  intro u C G F E A
  let B := (1 + T⁻¹ • (Gᴴ * F))⁻¹
  have hb : ResolventBounds (Gᴴ * F) G T B := resolvent_bounds ht (h.real_part hx V)
  have hp := hb.pinch_fixed d (expand_pinch d V hv g f)
  obtain ⟨X',R,hr,hd,hcap,hi,hmass,herr⟩ :=
    h.partner hx V hm hU A ht (pair_self_nonneg u) (recovered_cap u G)
  refine ⟨X',R,fun k => A k * B,hr,hd,?_,hcap,hi,hmass,herr⟩
  intro k
  have ha : pinch d (A k) = A k := recovered_pinch d V hv g u k
  rw [LocalFit.pinch_left d ha, hp]

end
end Collision.CubeRoot.Kernel
