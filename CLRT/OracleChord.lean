module

public import CLRT.Shift
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Oracle

private theorem likelihood_convex (a : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ => Real.exp (a * x - a ^ 2 / 2)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  have heq : a * (s • x + t • y) - a ^ 2 / 2 =
      s • (a * x - a ^ 2 / 2) + t • (a * y - a ^ 2 / 2) := by
    simp only [smul_eq_mul]
    linarith only [congrArg (fun r : ℝ => r * (a ^ 2 / 2)) hst]
  dsimp only
  rw [heq]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) hs ht hst

private theorem chord_sign {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {z : ℝ} (hz : 0 < z) :
    ∃ c m : ℝ, (∀ x, |x| ≤ z → f x ≤ c + m * x) ∧
      (∀ x, z < |x| → c + m * x ≤ f x) := by
  let m := (f z - f (-z)) / (z - -z)
  have hs : -z < z := by linarith
  refine ⟨f (-z) - m * (-z), m, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    rcases hl.eq_or_lt with rfl | hl
    · exact le_of_eq (by ring)
    have h : (f x - f (-z)) / (x - -z) ≤ m :=
      hf.secant_mono (mem_univ _) (mem_univ _) (mem_univ _) hl.ne' hs.ne' hu
    linarith only [(div_le_iff₀ (sub_pos.mpr hl)).mp h]
  · intro x hx
    rcases lt_abs.mp hx with hu | hl
    · have hl := hs.trans hu
      have h : m ≤ (f x - f (-z)) / (x - -z) :=
        hf.secant_mono (mem_univ _) (mem_univ _) (mem_univ _) hs.ne' hl.ne' hu.le
      linarith only [(le_div_iff₀ (sub_pos.mpr hl)).mp h]
    · have hlt : x < -z := by linarith
      have h : (f x - f (-z)) / (x - -z) ≤ m :=
        hf.secant_mono (mem_univ _) (mem_univ _) (mem_univ _) hlt.ne hs.ne' (hlt.trans hs).le
      linarith only [(div_le_iff_of_neg (sub_neg.mpr hlt)).mp h]

private theorem adjusted_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (τ : Test Ω) (c m : ℝ) :
    (∫ x, τ.reject x * (Y x - (c + m * X x)) ∂P) =
      (∫ x, τ.reject x * Y x ∂P) -
        (c * (∫ x, τ.reject x ∂P) + m * (∫ x, τ.reject x * X x ∂P)) := by
  have heq : (fun x => τ.reject x * (Y x - (c + m * X x))) =
      (fun x => τ.reject x * Y x - (c * τ.reject x + m * (τ.reject x * X x))) := by
    funext x
    ring
  have h₁ := (τ.integrable P).const_mul c
  have h₂ := (τ.mul_integrable hX).const_mul m
  have hsum : Integrable (fun x => c * τ.reject x + m * (τ.reject x * X x)) P := h₁.add h₂
  rw [heq, integral_sub (τ.mul_integrable hY) hsum, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul]

/-- The two-tail cutoff maximizes the integral against any convex weight
among rejection rules with the same size and first moment. -/
theorem convex_chord_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hi : Integrable X P)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (he : Integrable (fun x => f (X x)) P)
    (ψ ρ : Test Ω) {z : ℝ} (hz : 0 < z)
    (hr : ∀ x, ρ.reject x = if z < |X x| then 1 else 0)
    (hs : (∫ x, ψ.reject x ∂P) = ∫ x, ρ.reject x ∂P)
    (hm : (∫ x, ψ.reject x * X x ∂P) = ∫ x, ρ.reject x * X x ∂P) :
    (∫ x, ψ.reject x * f (X x) ∂P) ≤ ∫ x, ρ.reject x * f (X x) ∂P := by
  obtain ⟨c, m, inside, outside⟩ := chord_sign hf hz
  have hres : Integrable (fun x => f (X x) - (c + m * X x)) P :=
    he.sub ((integrable_const c).add (hi.const_mul m))
  have hcomp : (∫ x, ψ.reject x * (f (X x) - (c + m * X x)) ∂P) ≤
      ∫ x, ρ.reject x * (f (X x) - (c + m * X x)) ∂P := by
    refine integral_mono (ψ.mul_integrable hres) (ρ.mul_integrable hres) ?_
    intro x
    dsimp only
    rw [hr x]
    split
    next hx =>
      exact mul_le_mul_of_nonneg_right (ψ.bounds x).2
        (sub_nonneg.mpr (outside _ hx))
    next hx =>
      exact mul_le_mul_of_nonpos_right (ψ.bounds x).1
        (sub_nonpos.mpr (inside _ (le_of_not_gt hx)))
  rw [adjusted_integral hi he ψ, adjusted_integral hi he ρ, hs, hm] at hcomp
  exact (sub_le_sub_iff_right _).mp hcomp

/-- `cor:rate`, first paragraph of the proof in `sec:dirproof`. Matching
size and first moment cancel the affine chord through the two cutoffs.
In the Gaussian application both first moments are zero. -/
theorem chord_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hi : Integrable X P) (a : ℝ)
    (he : Integrable (fun x => Real.exp (a * X x - a ^ 2 / 2)) P)
    (ψ ρ : Test Ω) {z : ℝ} (hz : 0 < z)
    (hr : ∀ x, ρ.reject x = if z < |X x| then 1 else 0)
    (hs : (∫ x, ψ.reject x ∂P) = ∫ x, ρ.reject x ∂P)
    (hm : (∫ x, ψ.reject x * X x ∂P) = ∫ x, ρ.reject x * X x ∂P) :
    (∫ x, ψ.reject x * Real.exp (a * X x - a ^ 2 / 2) ∂P) ≤
      ∫ x, ρ.reject x * Real.exp (a * X x - a ^ 2 / 2) ∂P :=
  convex_chord_bound X hi (likelihood_convex a) he ψ ρ hz hr hs hm

end CLRT.Oracle
