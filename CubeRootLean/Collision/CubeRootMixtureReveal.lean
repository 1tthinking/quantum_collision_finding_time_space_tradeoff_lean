module

public import Collision.CubeRootMixtureMass
public import Collision.CubeRootSampleBudget
public import Collision.CubeRootTagMixture
import Mathlib.Tactic

/-! # Clipping the records of a trajectory

An arbitrary set of rows can be used if the total squared mass at each
database is a subconvex combination of prefix masses. The row amplitudes
need not be a mixture. In particular, sign tags may be kept coherent.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression LocalFit Sampling
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B I J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] [Fintype I] [Fintype J] {T : ℕ} {m ε ρ θ : ℝ}
  {init : B → Q → ℂ}
  (A : (X → Bool) → Matrix I (Database X Y × J) ℂ)

/-- Keep the visible assignment fixed and expose only records of hidden cells. -/
def mixtureReveal (F : X → Bool) (d : Database X Y) :=
  revealColumns (restrictColumns (A F) (fun j => outside (F,F) j.1) d)
    (fun i j => if F i then j.1 i else none)

/-- The joint probability of the two sets of coins and the database. -/
def mixtureWeight (ρ θ : ℝ) (z : Draw X Y) : ℝ :=
  coinWeight ρ θ z.1 * ∑ j, ∑ r, ‖A z.1.2 r (z.2,j)‖^2

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] [Fintype X] [Fintype J] in
private theorem sampled_hidden (b F : X → Bool) (j : Database X Y × J) :
    sampledString (fun i (j : Database X Y × J) => if F i then j.1 i else none) b j =
      sampled ((b,F),j.1) := by
  funext i
  cases hb : b i <;> cases hf : F i <;> simp [sampled,thin,sampledString,hb,hf]

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] [Fintype X] [Fintype J] in
private theorem extra_hidden (b F : X → Bool) (j : Database X Y × J) (i : X) :
    extraLabel (fun i (j : Database X Y × J) => if F i then j.1 i else none) b i j =
      target ((b,F),j.1) i := by
  cases hb : b i <;> cases hf : F i <;> simp [target,extraLabel,hb,hf]

private theorem mass_fiber (b F : X → Bool) (d s : Database X Y) (f : Draw X Y → ℝ) :
    ∑ z with observe z = ((b,F),d,s), mixtureWeight A ρ θ z * f z =
      coinWeight ρ θ (b,F) * ∑ D : Database X Y,
        if outside (F,F) D = d ∧ sampled ((b,F),D) = s then
          (∑ j, ∑ r, ‖A F r (D,j)‖^2) * f ((b,F),D) else 0 := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single (b,F)]
  · rw [mul_sum]
    refine sum_congr rfl fun D _ => ?_
    simp only [observe, Prod.mk.injEq, true_and, mixtureWeight]
    change (if outside (F,F) D = d ∧ sampled ((b,F),D) = s then _ else _) = _
    split <;> simp [mul_assoc]
  · intro c _ hc
    exact sum_eq_zero fun D _ => by simp [observe,hc]
  · simp

theorem mixture_source (b F : X → Bool) (d s : Database X Y) :
    ∑ z with observe z = ((b,F),d,s), mixtureWeight A ρ θ z =
      coinWeight ρ θ (b,F) * hs ((mixtureReveal A F d).X b s) := by
  have e := mass_fiber A (ρ := ρ) (θ := θ) b F d s (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  simp only [hs, mass]
  rw [sum_comm (s := (univ : Finset I)), Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  by_cases hd : outside (F,F) D = d <;> by_cases hs : sampled ((b,F),D) = s <;>
    simp [mixtureReveal,revealColumns,restrictColumns,sampled_hidden,hd,hs]

theorem mixture_target (b F : X → Bool) (d s : Database X Y) (i : X) (y : Option Y) :
    ∑ z with observe z = ((b,F),d,s), mixtureWeight A ρ θ z * outcome z i y =
      coinWeight ρ θ (b,F) * hs ((mixtureReveal A F d).Y b s i y) := by
  rw [mass_fiber A b F d s (fun z => outcome z i y)]
  simp only [hs, mass]
  rw [sum_comm (s := (univ : Finset I)), Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  by_cases hd : outside (F,F) D = d <;> by_cases hs : sampled ((b,F),D) = s <;>
    by_cases hy : target ((b,F),D) i = y <;>
    simp [mixtureReveal,revealColumns,restrictColumns,sampled_hidden,extra_hidden,outcome,hd,hs,hy]

private theorem mixture_scale (b F : X → Bool) (d s : Database X Y) (c m : ℝ) :
    (∑ i, ∑ y ∈ badLabels c m (nonblank (mixtureWeight A ρ θ) ((b,F),d,s)) i,
      ∑ z with observe z = ((b,F),d,s), mixtureWeight A ρ θ z * outcome z i (some y)) =
    coinWeight ρ θ (b,F) * recordBadMass ((mixtureReveal A F d).Y b s)
      ((mixtureReveal A F d).prob b s) c m := by
  simp only [mixture_target, ← mul_sum]
  by_cases h : coinWeight ρ θ (b,F) = 0
  · simp [h]
  have hp : probability (mixtureWeight A ρ θ) ((b,F),d,s) = (mixtureReveal A F d).prob b s := by
    funext i y
    rw [probability, conditionalCount, mixture_source, mixture_target, mul_div_mul_left _ _ h,
      hs_trace, hs_trace]
    rfl
  unfold nonblank
  rw [hp]
  rfl

def mixtureBadMass (ρ c m : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (mixtureReveal A F d).bad c m b) ρ

theorem mixtureBadMass_eq (ρ θ c m : ℝ) :
    mean (mixtureBadMass A ρ c m) θ =
      ∑ z, mixtureWeight A ρ θ z * ∑ i, ∑ y ∈
        badLabels c m (nonblank (mixtureWeight A ρ θ) (observe z)) i, outcome z i (some y) := by
  let w := mixtureWeight A ρ θ
  let f (g : Data X Y) (z : Draw X Y) :=
    w z * ∑ i, ∑ y ∈ badLabels c m (nonblank w g) i, outcome z i (some y)
  symm
  calc
    _ = ∑ g, ∑ z with observe z = g, f (observe z) z := by
      simpa only [mem_univ, filter_true] using
        (sum_fiberwise_eq_sum_filter univ univ observe (fun z => f (observe z) z)).symm
    _ = ∑ g, ∑ z with observe z = g, f g z :=
      sum_congr rfl fun g _ => sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = ∑ b, ∑ F, ∑ d, ∑ s, coinWeight ρ θ (b,F) * recordBadMass
        ((mixtureReveal A F d).Y b s) ((mixtureReveal A F d).prob b s) c m := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => sum_congr rfl fun F _ => sum_congr rfl fun d _ =>
        sum_congr rfl fun s _ => ?_
      rw [← mixture_scale]
      simp only [f,w,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [mixtureBadMass,mean,Reveal.bad,coinWeight,mul_sum,mul_assoc]

variable [Nonempty Y]

theorem sampleBadMass_subconvex
    (hw : ∀ θ, 0 ≤ θ → θ ≤ ε → SubconvexDraw init T ρ θ (mixtureWeight A ρ θ))
    (hcard : Fintype.card X = Fintype.card Y) (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (mixtureBadMass A ρ (ε⁻¹^2) m) ≤
      1024 * log (2 * Fintype.card Y) * (ε*m) := by
  let K := 1024 * log (2 * Fintype.card Y) * (ε*m)
  have h (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) ε) :
      mean (mixtureBadMass A ρ (ε⁻¹^2) m) θ ≤ K := by
    rw [mixtureBadMass_eq]
    exact badLabels_subconvex (hw θ hθ.1 hθ.2) hcard hi he he' hscale hm hr hr' hθ.1 hθ.2
  rw [sampleCost, div_le_iff₀ he]
  apply (intervalIntegral.integral_mono_on he.le ((continuous_mean _).intervalIntegrable _ _)
    (continuous_const (y := K) |>.intervalIntegrable _ _) h).trans_eq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

variable [DecidableEq B] {t n : ℕ} (L : Circuit X Y Q B t) (D : Circuit X Y Q B n)
    (k₀ : B)

omit [Nonempty Y] [DecidableEq Y] in
theorem subconvexDraw_stop (ht : t+n ≤ T+1)
    (hA : ∀ F E, (∑ j, ∑ i, ‖A F i (E,j)‖^2) =
      L.stopMean D k₀ (fun _ P => massAt P init (mask (F,F)) E)) :
    SubconvexDraw init T ρ θ (mixtureWeight A ρ θ) := by
  intro f C hC hf
  have he (z : Draw X Y) :
      mixtureWeight A ρ θ z * f z =
        L.stopMean D k₀ (fun _ P => drawWeight P init ρ θ z * f z) := by
    rw [mixtureWeight, hA, Circuit.stopMean_mul, mul_comm, Circuit.stopMean_mul]
    congr 1
    funext k P
    rw [mul_comm]
    rfl
  simp only [he, Circuit.stopMean_sum]
  exact L.stopMean_le D k₀ _ hC (fun k hk P => hf k (hk.trans ht) P)

theorem sampleBadMass_stop (ht : t+n ≤ T+1)
    (hA : ∀ F E, (∑ j, ∑ i, ‖A F i (E,j)‖^2) =
      L.stopMean D k₀ (fun _ P => massAt P init (mask (F,F)) E))
    (hcard : Fintype.card X = Fintype.card Y) (hi : ∑ b, mass (init b) ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) :
    sampleCost ε (mixtureBadMass A ρ (ε⁻¹^2) m) ≤
      1024 * log (2 * Fintype.card Y) * (ε*m) :=
  sampleBadMass_subconvex A (fun _ _ _ => subconvexDraw_stop A L D k₀ ht hA)
    hcard hi he he' hscale hm hr hr'

end
end Collision.CubeRoot.Records
