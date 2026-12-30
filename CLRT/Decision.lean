module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace CLRT

/-- Section 2.1. A decision rule allows arbitrary measurable randomization. -/
structure Test (Ω : Type*) [MeasurableSpace Ω] where
  reject : Ω → ℝ
  measurable : Measurable reject
  bounds : ∀ ω, reject ω ∈ Icc (0 : ℝ) 1

variable {Ω Θ : Type*} [MeasurableSpace Ω]

def Test.Binary (φ : Test Ω) : Prop := ∀ ω, φ.reject ω = 0 ∨ φ.reject ω = 1

theorem Test.integrable (φ : Test Ω) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable φ.reject μ := by
  refine (integrable_const (1 : ℝ)).mono' φ.measurable.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (φ.bounds ω).1]
  exact (φ.bounds ω).2

/-- Section 2.1. Power under the sampling law indexed by θ. -/
def power (P : Θ → Measure Ω) (φ : Test Ω) (θ : Θ) : ℝ :=
  ∫ ω, φ.reject ω ∂P θ

theorem power_mem (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (φ : Test Ω) (θ : Θ) : power P φ θ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => (φ.bounds ω).1, ?_⟩
  have h := integral_mono (φ.integrable (P θ)) (integrable_const (1 : ℝ))
    (fun ω => (φ.bounds ω).2)
  simpa [power] using h

variable (P : Θ → Measure Ω) (H : Θ → Prop)

open scoped Classical in
/-- Section 2.1. H is the structural null, even at parameters with identical laws. -/
def risk (φ : Test Ω) (θ : Θ) : ℝ :=
  if H θ then power P φ θ else 1 - power P φ θ

def WeaklyImproves (ψ φ : Test Ω) : Prop := ∀ θ, risk P H ψ θ ≤ risk P H φ θ

def Dominates (ψ φ : Test Ω) : Prop :=
  WeaklyImproves P H ψ φ ∧ ∃ θ, risk P H ψ θ < risk P H φ θ

def Admissible (φ : Test Ω) : Prop := ¬ ∃ ψ : Test Ω, Dominates P H ψ φ

def Level (α : ℝ) (φ : Test Ω) : Prop := ∀ θ, H θ → power P φ θ ≤ α

def Similar (α : ℝ) (φ : Test Ω) : Prop := ∀ θ, H θ → power P φ θ = α

/-- Section 2.1. The risk ordering reverses the power ordering off the null. -/
theorem weaklyImproves_iff (ψ φ : Test Ω) :
    WeaklyImproves P H ψ φ ↔
      (∀ θ, H θ → power P ψ θ ≤ power P φ θ) ∧
      (∀ θ, ¬ H θ → power P φ θ ≤ power P ψ θ) := by
  constructor
  · intro h
    exact ⟨fun θ hθ => by simpa only [risk, hθ, ↓reduceIte, sub_le_sub_iff_left] using h θ,
      fun θ hθ => by simpa only [risk, hθ, ↓reduceIte, sub_le_sub_iff_left] using h θ⟩
  · rintro ⟨h₀, h₁⟩ θ
    by_cases hθ : H θ
    · simpa only [risk, hθ, ↓reduceIte, sub_le_sub_iff_left] using h₀ θ hθ
    · simpa only [risk, hθ, ↓reduceIte, sub_le_sub_iff_left] using h₁ θ hθ

/-- Section 2.1. Null and alternative parameters with identical distributions must tie. -/
theorem weaklyImproves_tie {ψ φ : Test Ω} (h : WeaklyImproves P H ψ φ)
    {θ₀ θ₁ : Θ} (hn : H θ₀) (ha : ¬ H θ₁) (hs : P θ₁ = P θ₀) :
    power P ψ θ₁ = power P φ θ₁ := by
  obtain ⟨h₀, h₁⟩ := (weaklyImproves_iff P H ψ φ).mp h
  exact le_antisymm (by simpa only [power, hs] using h₀ θ₀ hn) (h₁ θ₁ ha)

/-- Section 2.1. The risk comparison reduces to equality whenever every
weak improvement has the same power function. -/
theorem admissible_of_power_eq (φ : Test Ω)
    (heq : ∀ ψ : Test Ω, WeaklyImproves P H ψ φ → ∀ θ, power P ψ θ = power P φ θ) :
    Admissible P H φ := by
  rintro ⟨ψ, h, θ, hlt⟩
  unfold risk at hlt
  rw [heq ψ h θ] at hlt
  exact lt_irrefl _ hlt

/-- Section 2, before `prop:conditional`. Continuity in the coefficient at
each first stage forces a level-α weak improvement to be similar. -/
theorem similar_of_continuous {E : Type*} (Q : ℝ × E → Measure Ω) (β₀ α : ℝ)
    (ψ φ : Test Ω) (hφ : Similar Q (fun θ => θ.1 = β₀) α φ)
    (hl : Level Q (fun θ => θ.1 = β₀) α ψ)
    (hpow : ∀ β w, β ≠ β₀ → power Q φ (β, w) ≤ power Q ψ (β, w))
    (hc : ∀ τ : Test Ω, ∀ w, ContinuousAt (fun β => power Q τ (β, w)) β₀) :
    Similar Q (fun θ => θ.1 = β₀) α ψ := by
  rintro ⟨β, w⟩ (h : β = β₀)
  subst β
  refine le_antisymm (hl _ rfl) ?_
  rw [← hφ (β₀, w) rfl]
  exact le_of_tendsto_of_tendsto
    ((hc φ w).continuousWithinAt (s := {β₀}ᶜ))
    ((hc ψ w).continuousWithinAt (s := {β₀}ᶜ))
    (eventually_mem_nhdsWithin.mono fun β hβ => hpow β w hβ)

/-- `eq:gain`. Positivity holds at precisely the identified alternatives. -/
def gainFloor (δ a b : ℝ) : ℝ := δ * a ^ 2 * Real.exp (-(a ^ 2 + b ^ 2) / 2)

theorem gainFloor_pos {δ a : ℝ} (hδ : 0 < δ) (ha : a ≠ 0) (b : ℝ) :
    0 < gainFloor δ a b :=
  mul_pos (mul_pos hδ (sq_pos_of_ne_zero ha)) (Real.exp_pos _)

/-- `thm:main`. Decision-theoretic implication of unconditional size equality
and `eq:gain` for one common test. The function a can also vanish off H. -/
theorem dominates_of_gain (ψ φ : Test Ω) (a b : Θ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hnull : ∀ θ, H θ → a θ = 0)
    (hid : ∃ θ, a θ ≠ 0)
    (htie : ∀ θ, a θ = 0 → power P ψ θ = power P φ θ)
    (hgain : ∀ θ, a θ ≠ 0 → gainFloor δ (a θ) (b θ) ≤ power P ψ θ - power P φ θ) :
    Dominates P H ψ φ := by
  have hstrict : ∀ θ, a θ ≠ 0 → power P φ θ < power P ψ θ := fun θ ha =>
    sub_pos.mp (lt_of_lt_of_le (gainFloor_pos hδ ha _) (hgain θ ha))
  constructor
  · apply (weaklyImproves_iff P H ψ φ).mpr
    refine ⟨fun θ hn => (htie θ (hnull θ hn)).le, ?_⟩
    intro θ _
    by_cases h : a θ = 0
    · exact (htie θ h).ge
    · exact (hstrict θ h).le
  · obtain ⟨θ, ha⟩ := hid
    have hn : ¬ H θ := fun h => ha (hnull θ h)
    exact ⟨θ, by simpa only [risk, hn, ↓reduceIte, sub_lt_sub_iff_left] using hstrict θ ha⟩

end CLRT
