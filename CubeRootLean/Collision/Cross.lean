module

public import Collision.Segments
public import Collision.ReturnOperator

/-! # Correlated one-address changes (Proposition 5.1)

Swap the original label at the prefix address with the proposed common label. The
block then runs on an ordinary product-law oracle. Only the incoming difference is
correlated with the label it proposes at the other address. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B] [DecidableEq B]

/-- The incoming one-address difference as a vector in the accessible register. -/
def prefixDelta {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (H : X → Y)
    (j : X) (a : Y) (h : History B t) : Register Q :=
  WithLp.toLp 2 (P.run init (update H j a) h - P.run init H h)

/-- An unnormalized cross-cut test. The first component of each ordered pair is
the changed prefix address, the second is the reprogrammed suffix address. -/
def crossEnergy {t b : ℕ} (L : Circuit X Y Q B t) (init : B → Q → ℂ)
    (op : AddressPair X → Y → (X → Y) → Register Q →L[ℂ] BranchOutput b B Q) : ℝ :=
  ∑ p, 𝔼 H, 𝔼 a, ∑ h, ‖op p (H p.left) H (L.prefixDelta init H p.left a h)‖^2

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq B] in
private theorem segment_sub {b : ℕ} (P : Circuit X Y Q B b) (u v : Q → ℂ) (H : X → Y) :
    P.runSegment (u-v) H = P.runSegment u H - P.runSegment v H := by
  induction P with
  | start => rfl
  | step P O K ih =>
    funext ⟨e,k⟩ q
    let U := fun q => P.runSegment u H e ((O.perm H).symm q)
    let V := fun q => P.runSegment v H e ((O.perm H).symm q)
    simp only [runSegment, ih, Pi.sub_apply]
    change (K.map k (U-V)) q = (K.map k U - K.map k V) q
    rw [map_sub]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem delta_norm_segment {b : ℕ} (D : Circuit X Y Q B b) (κ : B) (H : X → Y)
    (i : X) (z : Y) (v : Register Q) :
    ‖D.deltaOp κ i z H v‖^2 = ∑ e, mass (D.runSegment v.ofLp (update H i z) e - D.runSegment v.ofLp H e) := by
  let F (e : B × Outcomes B b) := mass (D.runSegment ((seed κ v) e.1) (update H i z) e.2 -
    D.runSegment ((seed κ v) e.1) H e.2)
  have he : ‖D.deltaOp κ i z H v‖^2 = ∑ e, F (splitInitial B b e) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    change (∑ h, ∑ k, ‖D.run (seed κ v) (update H i z) h k - D.run (seed κ v) H h k‖^2) = _
    simp only [F, mass, Pi.sub_apply, run_is_segment]
  rw [he, Equiv.sum_comp, Fintype.sum_prod_type, sum_eq_single κ]
  · simp [F, seed]
  · intro j _ hj; simp [F, seed, Pi.single_eq_of_ne hj, mass]
  · simp

omit [Fintype Q] [Fintype B] [DecidableEq B] [Nonempty Y] in
theorem swap_resampling (j : X) (f : (X → Y) → Y → ℝ) :
    (𝔼 H, 𝔼 z, f H z) = 𝔼 H, 𝔼 z, f (update H j z) (H j) := by
  let e : ((X → Y) × Y) ≃ ((X → Y) × Y) :=
    ⟨fun (H,z) => (update H j z,H j), fun (H,z) => (update H j z,H j),
      by rintro ⟨H,z⟩; simp, by rintro ⟨H,z⟩; simp⟩
  have hp (g : ((X → Y) × Y) → ℝ) : (𝔼 x, g x) = 𝔼 H, 𝔼 z, g (H,z) := by
    simpa only [univ_product_univ] using expect_product univ univ g
  calc _ = 𝔼 p : (X → Y) × Y, f p.1 p.2 := (hp _).symm
       _ = 𝔼 p : (X → Y) × Y, f (update p.1 j p.2) (p.1 j) :=
         Fintype.expect_equiv e.symm _ _ fun p => by rcases p with ⟨H,z⟩; simp [e]
       _ = _ := hp _

private def flip : AddressPair X ≃ AddressPair X :=
  ⟨fun p => ⟨p.right,p.left,p.distinct.symm⟩, fun p => ⟨p.right,p.left,p.distinct.symm⟩,
    fun _ => rfl, fun _ => rfl⟩

omit [Nonempty Y] [DecidableEq B] in
theorem cross_symm {n : ℕ} (P : Circuit X Y Q B n) (init : B → Q → ℂ) (t : ℕ) :
    termNorm (P.crossTerm init t true) = termNorm (P.crossTerm init t false) := by
  have he (p : AddressPair X) (H : X → Y) (z : Y) (e : History B n × Q) :
      P.crossTerm init t true p H z e = P.crossTerm init t false (flip p) H z e := by
    simp [crossTerm, flip, update_comm p.distinct z z H]
  unfold termNorm
  simp only [he]
  congr 1
  exact flip.sum_comp (fun p => 𝔼 H, 𝔼 z, ∑ e, ‖P.crossTerm init t false p H z e‖^2)

omit [Nonempty Y] in
/-- Swapped-table form of the single-change term (the first display of Section 5). -/
theorem cross_resampled {t b : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (κ : B) :
    termNorm ((L.append D).crossTerm init t false)^2 =
    L.crossEnergy init (fun p => D.deltaOp κ p.right) := by
  have hpoint (p : AddressPair X) (H : X → Y) (z : Y) :
      (∑ e, ‖(L.append D).crossTerm init t false p H z e‖^2) =
      ∑ h, ‖D.deltaOp κ p.right z (update H p.left z) (L.prefixDelta init H p.left z h)‖^2 := by
    let A := update H p.left z
    let I := update A p.right z
    let u (h : History B t) := L.run init A h
    let v (h : History B t) := L.run init H h
    let F (he : History B t × Outcomes B b) := mass
      (D.runSegment (u he.1 - v he.1) I he.2 - D.runSegment (u he.1 - v he.1) A he.2)
    have he (e : History B (t+b)) (k : Q) :
        (L.append D).crossTerm init t false p H z (e,k) =
        (D.runSegment (u (splitHistory B t b e).1 - v (splitHistory B t b e).1) I (splitHistory B t b e).2 -
          D.runSegment (u (splitHistory B t b e).1 - v (splitHistory B t b e).1) A (splitHistory B t b e).2) k := by
      simp [crossTerm, kernel, append_twoOracle, u, v, I, A, segment_sub]; abel
    calc _ = ∑ e, F (splitHistory B t b e) := by simp only [Fintype.sum_prod_type, he, F, mass]
         _ = ∑ h, ∑ o, F (h,o) := ((splitHistory B t b).sum_comp F).trans (Fintype.sum_prod_type F)
         _ = _ := by simp only [delta_norm_segment]; rfl
  rw [termNorm, Real.sq_sqrt (by positivity)]
  simp only [crossEnergy, hpoint]
  apply sum_congr rfl
  intro p _
  rw [swap_resampling p.left]
  apply expect_congr rfl; intro H _
  apply expect_congr rfl; intro a _
  apply sum_congr rfl; intro h _
  simp only [update_idem, update_eq_self]
  have hneg : L.prefixDelta init (update H p.left a) p.left (H p.left) h = -(L.prefixDelta init H p.left a h) := by
    simp [prefixDelta]
  rw [hneg, map_neg, norm_neg]

omit [Nonempty Y] in
/-- Split the cross-cut test into revisiting and avoiding contributions. -/
theorem crossEnergy_split {t b : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (κ : B) :
    L.crossEnergy init (fun p => D.deltaOp κ p.right) ≤ 2 *
      (L.crossEnergy init (D.returnOp κ) +
       L.crossEnergy init (fun p => (D.avoid p.left).deltaOp κ p.right)) := by
  unfold crossEnergy
  simp only [← sum_add_distrib, ← expect_add_distrib, mul_sum, mul_expect]
  refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun a _ => sum_le_sum fun h _ => ?_
  let u := D.deltaOp κ p.right (H p.left) H (L.prefixDelta init H p.left a h)
  let v := (D.avoid p.left).deltaOp κ p.right (H p.left) H (L.prefixDelta init H p.left a h)
  change ‖u‖^2 ≤ 2 * (‖u-v‖^2 + ‖v‖^2)
  have hn := norm_le_norm_add_norm_sub' u v
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖u-v‖ - ‖v‖)]

end
end Collision.Circuit
