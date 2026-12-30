module

public import CLRT.ExactFavorMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian integration on the favorable moving shell in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open SlopeWindow Conditional
variable {x y d a b c C B r t z α H L E δ η ℓ l M R Q : ℝ} {n k : ℕ} {u : Fin (n+2) → ℝ}

/-- The useful part of the shell likelihood before radial integration
in `sec:angular`. The activation bound L will ensure ℓ²t²≥1. -/
def Lower (n : ℕ) (ℓ L c a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ≥ L, c*a^2*exp (t*radius ℓ a b - ℓ^2*t^2/2) /
      ((1+ℓ^2*t^2)*t^2*(1+t*radius ℓ a b)^(n+4)) ≤
    f t * sphereF (0:Fin (n+2)) ((b*t)^2)

theorem moving_lower (n : ℕ) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ {a b ℓ L z : ℝ}, 0 < a → 0 ≤ b → 0 < ℓ → 1 ≤ L →
    (∀ t ≥ L, 1 ≤ start ℓ t) → ∀ f : ℝ → ℝ,
    (∀ t ≥ L, ∀ l : ℝ, 0 ≤ l →
      (∀ d ∈ band (start ℓ t), ∀ y ∈ Icc (z/2) (2*z), l ≤ Reserve.kd n a (b*t) y d) →
      c * (chiSqLaw (n+1)).real (band (start ℓ t)) * l /
        (t^2 * sphereF (0:Fin (n+2)) ((b*t)^2)) ≤ f t) → Lower n ℓ L M a b f := by
  obtain ⟨c₁,h₁,hm⟩ := band_lower n
  obtain ⟨c₂,h₂,hk⟩ := kd_lower n
  refine ⟨c*c₁*c₂,by positivity,?_⟩
  intro a b ℓ L z ha hb hℓ hL hl f h t ht
  have hp := zero_lt_one.trans_le (hL.trans ht)
  have hr : 0 ≤ radius ℓ a b := sqrt_nonneg _
  have hf := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
  let J := c₂*a^2*exp (t*radius ℓ a b)/(1+t*radius ℓ a b)^(n+4)
  have hJ : 0 ≤ J := by unfold J;positivity
  have he := (div_le_iff₀ (by positivity : 0 < t^2*sphereF (0:Fin (n+2)) ((b*t)^2))).mp
    (h t ht J hJ (fun d hd y _ => hk hp.le ha.le hb d hd y))
  have hg := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm _ (hl t ht)) hc.le) hJ).trans he
  rw [start,ite_eq_right hℓ.ne'] at hg
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  refine (le_of_eq ?_).trans (hg.trans_eq (by ring))
  unfold J
  rw [sub_eq_add_neg,exp_add,neg_div]
  field_simp


def price (n : ℕ) (ℓ a b r : ℝ) :=
  (1+ℓ^2*(r+1)^2)*(r+1)^2*(1+(r+1)*radius ℓ a b)^(n+4)

theorem price_pos (n : ℕ) (ℓ a b : ℝ) (hr : 1 ≤ r) : 0 < price n ℓ a b r := by
  have hr' := zero_lt_one.trans_le hr
  unfold price radius;positivity


private theorem lower_on_band {f : ℝ → ℝ} (hf : Lower n ℓ L c a b f) (hc : 0 < c)
    (hL : 1 ≤ L) (hr : L ≤ r) (ht : t ∈ Icc r (r+1)) :
    c*a^2*exp (r*radius ℓ a b - ℓ^2*(r+1)^2/2)/price n ℓ a b r ≤
      f t * sphereF (0:Fin (n+2)) ((b*t)^2) := by
  have hr' := zero_lt_one.trans_le (hL.trans hr)
  have ht' := hr'.trans_le ht.1
  have hp : 0 ≤ radius ℓ a b := sqrt_nonneg _
  refine le_trans ?_ (hf _ (hr.trans ht.1))
  unfold price
  obtain ⟨h₁,h₂⟩ := ht
  gcongr


private theorem shell_transfer {f : ℝ → ℝ} (hu : colSq u = 1)
    (hi : Integrable (fun T => f (√(colSq T))) (gaussian (b • u)))
    (hp : ∀ t, 0 ≤ f t) (hr : 1 ≤ r)
    (hf : ∀ t ∈ Icc r (r+1), M ≤ f t * sphereF (0:Fin (n+2)) ((b*t)^2)) :
    exp (-(b^2)/2) * ((chiSqLaw (n+2)).real (band (r^2)) * M) ≤
      ∫ T, f (√(colSq T)) ∂gaussian (b • u) := by
  let g := (fun t : ℝ => t^2) ⁻¹' band (r^2)
  have hg : MeasurableSet g := (band_meas _).preimage (by fun_prop)
  have hm : Measurable (g.indicator (fun _ : ℝ => M)) := measurable_const.indicator hg
  let S : Set (Fin (n+2) → ℝ) := colSq ⁻¹' band (r^2)
  have hq : Measurable (colSq (ι:=Fin (n+2))) := by unfold colSq;fun_prop
  have hs : MeasurableSet S := (band_meas _).preimage hq
  have he (T : Fin (n+2) → ℝ) :
      g.indicator (fun _ : ℝ => M) (√(colSq T)) = S.indicator (fun _ => M) T := by
    have hh : √(colSq T) ∈ g ↔ T ∈ S := by
      change (√(colSq T))^2 ∈ band (r^2) ↔ colSq T ∈ band (r^2)
      rw [sq_sqrt (show 0 ≤ colSq T from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    by_cases h : T ∈ S
    · rw [indicator_of_mem (hh.mpr h),indicator_of_mem h]
    rw [indicator_of_notMem (mt hh.mp h),indicator_of_notMem h]
  have hg' : Integrable (fun T : Fin (n+2) → ℝ =>
      g.indicator (fun _ : ℝ => M) (√(colSq T))) (gaussian 0) := by
    simp only [he]
    exact (integrable_const _).indicator hs
  obtain ⟨hj,ht⟩ := Reserve.tilted_radius hu b hm hg'
  have hb : (chiSqLaw (n+2)).real (band (r^2)) * M =
      ∫ T : Fin (n+2) → ℝ, g.indicator (fun _ : ℝ => M) (√(colSq T)) ∂gaussian 0 := by
    simp only [he]
    rw [integral_indicator_const _ hs,smul_eq_mul,chiSqLaw,Measure.real_def,
      Measure.map_apply hq (band_meas _)]
    rfl
  rw [hb,← ht]
  refine integral_mono hj hi fun T => ?_
  dsimp only
  rw [div_le_iff₀ (sphereF_pos _ (sq_nonneg _))]
  by_cases h : √(colSq T) ∈ g
  · rw [indicator_of_mem h]
    have hp' : 0 ≤ √(colSq T) := sqrt_nonneg _
    have hr' := zero_lt_one.trans_le hr
    change r^2 ≤ √(colSq T)^2 ∧ √(colSq T)^2 ≤ r^2+1 at h
    exact hf _ ⟨by nlinarith [h.1],by nlinarith [h.2]⟩
  rw [indicator_of_notMem h]
  exact mul_nonneg (hp _) (sphereF_pos _ (sq_nonneg _)).le


/-- The exponent using the least favorable residual cost throughout
the shell, after canceling the angular denominator in `sec:angular`. -/
def gainExp (ℓ a b r : ℝ) :=
  r*(radius ℓ a b-b) - ℓ^2*(r+1)^2/2 - (r-b)^2/2

/-- Evaluate a lower bound inside any unit shell by integrating its
subinterval of squared radii [r²,r²+1]. -/
theorem favorable_shell (n : ℕ) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ {u : Fin (n+2) → ℝ} {a b ℓ L r : ℝ} {f : ℝ → ℝ},
    colSq u = 1 → 1 ≤ L → L ≤ r → Lower n ℓ L c a b f →
    Integrable (fun T => f (√(colSq T))) (gaussian (b • u)) →
    (∀ t, 0 ≤ f t) →
    M * a^2 * exp (gainExp ℓ a b r) / ((1+r^2)*price n ℓ a b r) ≤
      ∫ T, f (√(colSq T)) ∂gaussian (b • u) := by
  obtain ⟨K,hK,hm⟩ := band_lower (n+1)
  refine ⟨K*c,by positivity,?_⟩
  intro u a b ℓ L r f hu hL hr h hi hp
  have h₁ := hL.trans hr
  have hd := price_pos n ℓ a b h₁
  refine le_trans ?_ (shell_transfer hu hi hp h₁ (fun _ ht => lower_on_band h hc hL hr ht))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hm (r^2) (one_le_pow₀ h₁)) (by positivity)) (exp_pos _).le)
  rw [show gainExp ℓ a b r = -(b^2)/2 + (-(r^2)/2 + (r*radius ℓ a b - ℓ^2*(r+1)^2/2))
    by unfold gainExp; ring,exp_add,exp_add]
  field_simp

end CLRT.ExactFavor
