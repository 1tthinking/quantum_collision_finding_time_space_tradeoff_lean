module

public import Collision.CubeRootPoolRefit
import Mathlib.Tactic

/-! # The group comparator acts on the left

A tag preserved by the two Gram matrices is also preserved by a left
multiplier representing the clipped output. In a sampled group this
multiplier depends only on the string omitting the queried address.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Matrix Function
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section

variable {I J A V B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype V]
  [DecidableEq A] [DecidableEq V] [DecidableEq B] [DecidableEq I] [DecidableEq J]

omit [DecidableEq A] [DecidableEq V] in
theorem fitAt_action (X : Matrix I J ℂ) (Y : A → Option V → Matrix I J ℂ)
    (p : A → Option V → ℝ) (c m : ℝ) (i : A) (y : V) (tag : I → Bool)
    (hx : pinch tag (gram X) = gram X)
    (hy : pinch tag (gram (Y i (some y))) = gram (Y i (some y))) :
    ∃ M : Matrix I I ℂ, pinch tag M = M ∧ fitAt X Y p c m i y = M * Y i (some y) := by
  let u := clipScale c m (fun j v => p j (some v)) y i
  let Z := Y i (some y)
  change ∃ M : Matrix I I ℂ, pinch tag M = M ∧ X * average X Z u = M * Z
  have hu : 0 ≤ u := (clipScale_bounds _ _ _ _ _).1
  rcases hu.eq_or_lt with hz | hu
  · refine ⟨0, by ext; simp [pinch], ?_⟩
    have h0 : average X Z u = 0 := norm_le_zero_iff.mp
      (by simpa only [← hz, mul_zero] using norm_average_le X Z (le_of_eq hz))
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · refine ⟨_, sectorMap_fixed tag (gram_pos X) (gram_pos Z) hu, ?_⟩
    rw [sectorMap_mul _ _ _ _ hu, averageOutput, mul_average _ _ hu]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ha
    have ha' : 0 < a := zero_lt_one.trans_le ha.1
    have hs' : 0 < a*u^2 := by positivity
    have he := block_equation tag (gram_pos X) (gram_pos Z) hs'
    change pinch tag (gram Z) = gram Z at hy
    rw [hx, hy] at he
    dsimp only
    rw [produced, multiplier_output _ _ ha' hu, solution_output_unique X Z hs'
      (equation _ _ hs') he]

variable (X : Matrix I J ℂ) (ζ : A → J → Option V) (g : I → Option B) (addr : B → A)
    (c m : ℝ) (U : A → Bool) (i : A) (y : V) (u : B) (tag : I → Bool)

omit [Fintype A] [Fintype J] [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem sampledString_omit (j : A) (k : J) :
    sampledString (omitLabel ζ j) U k = update (sampledString ζ U k) j none := by
  funext a
  by_cases h : a = j
  · simp [sampledString, omitLabel, h]
  · simp [sampledString, omitLabel, update_of_ne h]

theorem groupFit_action (hne : i ≠ addr u)
    (hx : ∀ z, pinch tag (gram ((revealColumns (rowsOf X g (some u))
      (omitLabel ζ (addr u))).X U z)) =
      gram ((revealColumns (rowsOf X g (some u)) (omitLabel ζ (addr u))).X U z))
    (hy : ∀ z, pinch tag (gram ((revealColumns (rowsOf X g (some u))
      (omitLabel ζ (addr u))).Y U z i (some y))) =
      gram ((revealColumns (rowsOf X g (some u)) (omitLabel ζ (addr u))).Y U z i (some y))) :
    ∃ M : StringAt A V → Matrix I I ℂ, (∀ z, pinch tag (M z) = M z) ∧
      ∀ r k, groupFit X ζ g addr c m U i y u r (k, sampledString ζ U k) =
        ∑ l, M (sampledString (omitLabel ζ (addr u)) U k) r l *
          (if extraLabel ζ U i k = some y then rowsOf X g (some u) l k else 0) := by
  let j := addr u
  let D := rowsOf X g (some u)
  let η := omitLabel ζ j
  let S := revealColumns D ζ
  let S₀ := revealColumns D η
  have hlabel : extraLabel η U i = extraLabel ζ U i := by
    funext k
    simp only [η, extraLabel, omitLabel, update_of_ne (show i ≠ j from hne)]
  cases h : U (addr u) with
  | false =>
    have he (k : J) : sampledString η U k = sampledString ζ U k := by
      rw [sampledString_omit]
      have hn : sampledString ζ U k j = none := by simp [sampledString, j, h]
      rw [← hn, update_eq_self]
    have hs : sampledString η U = sampledString ζ U := funext he
    have hxm (z) : S.X U z = S₀.X U z := by simp only [S, S₀, revealColumns, hs]
    have hym (z) : S.Y U z i (some y) = S₀.Y U z i (some y) := by
      simp only [S, S₀, revealColumns, hs, hlabel]
    have existsMap (z) := fitAt_action (S.X U z) (S.Y U z)
      ((revealColumns X ζ).prob U z) c m i y tag
      (by rw [hxm]; exact hx z) (by rw [hym]; exact hy z)
    choose M hfix hmul using existsMap
    refine ⟨M, hfix, fun r k => ?_⟩
    rw [groupFit, ite_eq_right (by simp [h])]
    change fitAt (S.X U (sampledString ζ U k)) (S.Y U (sampledString ζ U k))
      ((revealColumns X ζ).prob U (sampledString ζ U k)) c m i y r k =
        ∑ l, M (sampledString η U k) r l * (if extraLabel ζ U i k = some y then D l k else 0)
    rw [hmul, he, Matrix.mul_apply]
    simp only [S, revealColumns, restrictColumns, Matrix.of_apply, ↓reduceIte, D]
  | true =>
    let W := splitReveal D η (ζ j)
    let P z := fun d => (W d).X U z
    let Z z a v := fun d => (W d).Y U z a v
    have existsMap (z) : ∃ M : Matrix I I ℂ, pinch tag M = M ∧
        pooledFitAt D ζ c m U i y j z = M * pool (Z z i (some y)) := by
      refine fitAt_action (pool (P z)) (fun a v => pool (Z z a v))
        (poolLaw (P z) (Z z)) c m i y tag ?_ ?_
      · rw [pool_gram, show ∑ d, gram (P z d) = gram (S₀.X U z) from
          splitReveal_sum D η (ζ j) U z]
        exact hx z
      · rw [pool_gram, show ∑ d, gram (Z z i (some y) d) = gram (S₀.Y U z i (some y)) from
          splitReveal_y D η (ζ j) U z i (some y)]
        exact hy z
    choose M hfix hmul using existsMap
    refine ⟨M, hfix, fun r k => ?_⟩
    rw [groupFit, ite_eq_left h]
    change pooledFitAt D ζ c m U i y j (update (sampledString ζ U k) j none)
      r (sampledString ζ U k j, k) = _
    rw [← sampledString_omit, hmul, Matrix.mul_apply]
    have hd : sampledString ζ U k j = ζ j k := by simp [sampledString, j, h]
    rw [hd]
    simp only [pool, Matrix.of_apply, Z, W, revealColumns, restrictColumns,
      hlabel, ↓reduceIte]
    simp only [η, ↓reduceIte, j, D]

end
end Collision.CubeRoot.LocalFit
