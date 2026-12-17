module

public import Collision.CubeRootPartnerMidpoint
import Mathlib.Tactic

/-! # A real Gram calculation for the common inverse

For each positive ratio x the feature g(x) has a companion f(x).
The mixed Gram entry is 2y/(x+y) times the ordinary Gram entry.
The symmetric part and the weighted symmetry follow by swapping
the two indices. Both statements apply to noncommuting matrices.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {ι β I J : Type} [Fintype ι] [Fintype β] [Fintype I] [Fintype J]

/-- Expand each matrix coefficient along a vector of real features. -/
def expand (g : ι → β → ℝ) (V : ι → Matrix J I ℂ) : Matrix (β × J) I ℂ :=
  Matrix.of fun b i => ∑ a, (g a b.1 : ℂ) * V a b.2 i

def pair (g f : β → ℝ) : ℝ := ∑ b, g b * f b

omit [Fintype I] in
theorem expand_product (g f : ι → β → ℝ) (V W : ι → Matrix J I ℂ) :
    (expand g V)ᴴ * expand f W =
      ∑ a, ∑ b, pair (g a) (f b) • ((V a)ᴴ * W b) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    expand, Matrix.of_apply, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Matrix.sum_apply, Matrix.smul_apply, pair, Complex.real_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (h : A → B → C → D → ℂ) :
      ∑ a, ∑ b, ∑ c, ∑ d, h a b c d = ∑ c, ∑ d, ∑ a, ∑ b, h a b c d := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (C × D)))
        (f := fun x y => h x.1 x.2 y.1 y.2))
  rw [swap]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- The mixed moment of the two features. -/
def Mixed (x : ι → ℝ) (g f : ι → β → ℝ) : Prop :=
  ∀ i j, pair (g i) (f j) = 2 * x j / (x i + x j) * pair (g i) (g j)

variable {x : ι → ℝ} {g f : ι → β → ℝ}

omit [Fintype ι] in
theorem Mixed.symmetry (h : Mixed x g f) (hx : ∀ i, 0 < x i) (i j : ι) :
    pair (g i) (f j) + pair (f i) (g j) = 2 * pair (g i) (g j) := by
  have comm (u v : β → ℝ) : pair u v = pair v u := by simp [pair, mul_comm]
  rw [comm (f i), h i j, h j i, comm (g j)]
  have hsum := add_pos (hx i) (hx j)
  rw [add_comm (x j)]
  field_simp
  ring

omit [Fintype I] in
theorem Mixed.real_part (h : Mixed x g f) (hx : ∀ i, 0 < x i)
    (V : ι → Matrix J I ℂ) :
    (expand g V)ᴴ * expand f V + ((expand g V)ᴴ * expand f V)ᴴ =
      (2:ℝ) • ((expand g V)ᴴ * expand g V) := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [expand_product, ← sum_add_distrib, Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← add_smul, h.symmetry hx i j, mul_smul]

def divided (x : ι → ℝ) (f : ι → β → ℝ) := fun i b => f i b / x i

omit [Fintype ι] in
theorem Mixed.reciprocal (h : Mixed x g f) (hx : ∀ i, 0 < x i) (i j : ι) :
    pair (g i) (divided x f j) = pair (divided x f i) (g j) := by
  have he (i j : ι) : pair (g i) (divided x f j) = pair (g i) (f j) / x j := by
    simp only [pair, divided, mul_div_assoc, Finset.sum_div]
  have comm (u v : β → ℝ) : pair u v = pair v u := by simp [pair, mul_comm]
  rw [comm (divided x f i), he, he, h i j, h j i, comm (g j), add_comm (x j)]
  have hi := hx i
  have hj := hx j
  field_simp

omit [Fintype I] in
/-- Symmetry of the weighted term with any Hermitian output matrix. -/
theorem Mixed.weighted (h : Mixed x g f) (hx : ∀ i, 0 < x i)
    (V : ι → Matrix J I ℂ) {M : Matrix J J ℂ} (hm : Mᴴ = M) :
    (expand g V)ᴴ * expand (divided x f) (fun i => M * V i) =
      (expand (divided x f) (fun i => M * V i))ᴴ * expand g V := by
  rw [expand_product, expand_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.reciprocal hx i j, conjTranspose_mul, hm, Matrix.mul_assoc]

/-- The second matrix identity for the common inverse. -/
theorem Mixed.commutator (h : Mixed x g f) (hx : ∀ i, 0 < x i)
    (V : ι → Matrix J I ℂ) {M : Matrix J J ℂ} (hm : Mᴴ = M)
    {C : Matrix I I ℂ} (hc : Cᴴ = C) :
    let G := expand g V
    let F := expand f V
    let E := F * C - expand (divided x f) (fun i => M * V i)
    let H := Gᴴ * F
    H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G := by
  dsimp only
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hc, Matrix.mul_sub, Matrix.sub_mul,
    h.weighted hx V hm]
  simp only [Matrix.mul_assoc]
  abel

/-- Use the two Gram identities to obtain the common input and
the three estimates. No commutation assumption on the state is needed. -/
theorem Mixed.partner [DecidableEq I] {κ L W : Type}
    [Fintype κ] [Fintype L] [Fintype W]
    {X : Matrix I L ℂ} {Y : κ → Matrix I W ℂ} {U : κ → Matrix I I ℂ}
    (h : Mixed x g f) (hx : ∀ i, 0 < x i)
    (V : ι → Matrix J I ℂ) {M : Matrix J J ℂ} (hm : Mᴴ = M)
    (hU : MidpointFamily X Y U) (A : κ → Matrix I I ℂ)
    {T a : ℝ} (ht : 0 < T) (ha : 0 ≤ a)
    (havg : ∀ z, ∑ k, mass (A k *ᵥ z) ≤ a * mass (expand g V *ᵥ z)) :
    let C := CFC.sqrt (X * Xᴴ)
    let G := expand g V
    let F := expand f V
    let E := F * C - expand (divided x f) (fun i => M * V i)
    let B := (1 + T⁻¹ • (Gᴴ * F))⁻¹
    let Z := fun k => A k * B
    ∃ (X' : Matrix I L ℂ) (R : κ → Matrix I L ℂ),
      (∃ D : Matrix L L ℂ, X' = X * D) ∧
      (∀ k, ∃ D : Matrix W L ℂ, X' + R k = Y k * D) ∧
      LeftCap Z (a*T) ∧
      T * hs (X - X') ≤ hs (F * C) ∧
      (∑ k, hs (R k)) ≤ 4 * ∑ k, coinInfo (X * Xᴴ) (Y k * (Y k)ᴴ) ∧
      (∑ k, hs (R k - Z k * X)) ≤ 8 * a * hs E + 2 * ∑ k, hs (A k * C - U k * C) := by
  have hc : (CFC.sqrt (X * Xᴴ))ᴴ = CFC.sqrt (X * Xᴴ) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  exact hU.partner A ht (h.real_part hx V) rfl (h.commutator hx V hm hc) ha havg

end
end Collision.CubeRoot.Kernel
