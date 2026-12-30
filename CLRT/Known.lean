module

public import CLRT.Independence
public import CLRT.Reduction
public import CLRT.WeightedPower

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT

/-- `sec:clrt` at k=n+2. The actual conditional quantile, with its
measurability proof and the same strict rejection convention as the paper. -/
def knownRule (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : Test Data :=
  clrt _ (knownCritical_measurable n hα)

/-- `lem:positive` for a particular tilt. Here the central law, alternative
space, CLRT, likelihood weights, agreement region and calibration are fixed.
This is the remaining positive-infimum proposition, not an assumed axiom. -/
def DualBound (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ξ τ : ℝ) : Prop :=
  PositiveDual (centralData (n+2)) (knownRule n hα) α ξ τ
    (kernel_conditions (0 : Fin (n+2)))

/-- `thm:main`, k=n+2. The only mathematical input beyond the
parameter restrictions is the conclusion of `lem:positive` at one tilt. -/
theorem known_improvement_of_dual (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ) (hp : DualBound n hα ξ τ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ :=
  improvement_of_positive_dual (0 : Fin (n+2)) (chiSqLaw_tail_strict n)
    (centralData_factor (n+1)) hξ hτ (knownRule n hα)
    (clrt_binary (knownCritical_measurable n hα))
    (calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ)) hp

/-- `thm:main`. A single nonrandomized statistic-based rule dominates
simultaneously across all structural coordinate maps, including every
first-stage strength. The restriction to tests of the statistics applies
to the witness. The definition of admissibility is unrestricted. -/
theorem common_dominator_of_dual (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ) (hp : DualBound n hα ξ τ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ C : Coordinates, Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
        (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨ψ, δ, imp⟩ := known_improvement_of_dual n hα hξ hτ hp
  exact ⟨ψ, δ, imp, fun C => imp.dominates 0 C (known_clrt_condSimilar n hα)⟩

/-- `thm:main`. Conditional on the positive dual bound at one tilt and
one cutoff, inadmissibility in the Gaussian structural experiment follows. -/
theorem inadmissible_of_dual (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ) (hp : DualBound n hα ξ τ) (C : Coordinates) :
    ¬ Admissible (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
      (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨ψ, _, _, h⟩ := common_dominator_of_dual n hα hξ hτ hp
  exact fun ha => ha ⟨asTest ψ _, h C⟩

end CLRT
