module

public import CLRT.Decision
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory

namespace CLRT

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Section 2.1. Ignore a residual observation. -/
def Test.lift (E : Type*) [MeasurableSpace E] (φ : Test Ω) : Test (Ω × E) :=
  ⟨fun z => φ.reject z.1, φ.measurable.comp measurable_fst, fun z => φ.bounds z.1⟩

/-- Section 2.1. Average any full-data rule over an independent residual
whose law does not depend on the parameter. -/
def Test.average (ν : Measure E) [IsProbabilityMeasure ν] (ψ : Test (Ω × E)) : Test Ω where
  reject x := ∫ e, ψ.reject (x, e) ∂ν
  measurable := ψ.measurable.stronglyMeasurable.integral_prod_right'.measurable
  bounds x := by
    let τ : Test E := ⟨fun e => ψ.reject (x, e),
      ψ.measurable.comp (measurable_const.prodMk measurable_id), fun e => ψ.bounds (x, e)⟩
    exact power_mem (fun _ : Unit => ν) τ ()

variable (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
  (ν : Measure E) [IsProbabilityMeasure ν]

/-- Section 2.1. This identity holds for every distribution of the retained
coordinates, including their conditional law at any fixed value of T. -/
theorem power_average (ψ : Test (Ω × E)) (θ : Θ) :
    power P (ψ.average ν) θ = power (fun i => (P i).prod ν) ψ θ :=
  (integral_prod ψ.reject (ψ.integrable ((P θ).prod ν))).symm

theorem power_lift (φ : Test Ω) (θ : Θ) :
    power (fun i => (P i).prod ν) (φ.lift E) θ = power P φ θ := by
  rw [← power_average P ν]
  simp [power, Test.average, Test.lift]

/-- `eq:experiment`. Adjoining independent parameter-free observations
preserves and reflects admissibility in the class of randomized tests. -/
theorem admissible_prod_iff (H : Θ → Prop) (φ : Test Ω) :
    Admissible (fun i => (P i).prod ν) H (φ.lift E) ↔ Admissible P H φ := by
  have liftEq (τ : Test Ω) (θ : Θ) :
      risk (fun i => (P i).prod ν) H (τ.lift E) θ = risk P H τ θ := by
    unfold risk
    rw [power_lift]
  have avgEq (ψ : Test (Ω × E)) (θ : Θ) :
      risk P H (ψ.average ν) θ = risk (fun i => (P i).prod ν) H ψ θ := by
    unfold risk
    rw [power_average]
  constructor
  · rintro h ⟨τ, hw, θ, hs⟩
    apply h
    exact ⟨τ.lift E, fun i => by simpa only [liftEq] using hw i,
      θ, by simpa only [liftEq] using hs⟩
  · rintro h ⟨ψ, hw, θ, hs⟩
    apply h
    exact ⟨ψ.average ν, fun i => by simpa only [avgEq, liftEq] using hw i,
      θ, by simpa only [avgEq, liftEq] using hs⟩

end CLRT
