module

public import CLRT.Main

/-!
# The fixed-tilt lower bound

Retain the tilt when converting Lemma 1's statistic-space gain to
ordinary unconditional power. Retain calibration on the entire
statistic space as well, so the family can later be mixed and purified.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Floor

variable {α ξ c τ : ℝ}

private theorem from_factor {ν : Measure (ℝ × ℝ)} {μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ht : StrictAntiOn (Rearrange.tail μ) (Ici 0)) {P : Measure Data}
    (he : P = ν.prod μ) (hξ : 0 ≤ ξ) {F : ℝ → ℝ}
    (φ : Test Data) (hb : φ.Binary)
    (hφ : φ.reject ∈ calibratedTests P coordQ α (agreement ξ) φ.reject)
    (h : KernelConditions P F) (hp : PositiveDual P φ α ξ τ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ : Test Data, ψ.Binary ∧
      ψ.reject ∈ calibratedTests P coordQ α (agreement ξ) φ.reject ∧
      ∀ i : Alt, δ * i.a^2 * Real.exp (-(1-τ)*(i.a^2+i.b^2)/2) ≤
        kernelGain P F φ.reject ψ.reject i := by
  subst P
  exact binary_floor_of_positive_dual ν μ ht hξ φ hb hφ h hp

/-- `eq:floor`. The fixed-tilt power floor holds at both signs of each
shift, every unit direction, and on the omitted line. -/
def TiltBound (k : ℕ) (φ ψ : Test Data) (δ τ : ℝ) : Prop :=
  ∀ a b : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → a ≠ 0 →
    δ * a^2 * Real.exp (-(1-τ)*(a^2+b^2)/2) ≤ meanPower ψ a b u - meanPower φ a b u

/-- `eq:floor`. Keep the agreement and size restrictions in the central
statistic experiment for a second rearrangement after mixing. -/
theorem fixed_tilt_calibrated (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hu : τ < min (1/2) (c/2)) :
    ∃ ψ : Test Data, ∃ δ : ℝ, 0 < δ ∧ ψ.Binary ∧
      ψ.reject ∈ calibratedTests (centralData (n+2)) coordQ α (agreement ξ) (knownRule n hα).reject ∧
      TiltBound (n+2) (knownRule n hα) ψ δ τ := by
  let j := (0 : Fin (n+2))
  obtain ⟨δ,hd,ψ,hb,hψ,hg⟩ := from_factor (τ := τ) (chiSqLaw_tail_strict n)
    (centralData_factor (n+1)) hξ (knownRule n hα)
    (clrt_binary (knownCritical_measurable n hα))
    (calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ))
    (kernel_conditions j) (lemma_one n hα hξ hc he hτ hu)
  refine ⟨ψ,δ,hd,hb,hψ,?_⟩
  intro a b u hu ha
  let i : Alt := ⟨|a|,|b|,abs_pos.mpr ha,abs_nonneg b⟩
  have hh := hg i
  rw [mixture_gain j i hu] at hh
  simpa only [i,sq_abs,meanPower_abs _ _ _ hu] using hh

/-- `eq:gain`. A nonnegative tilt implies the basic improvement at the
same agreement cutoff and with the same positive multiplicative constant. -/
theorem improvement_of_tilt {k : ℕ} (hk : 0 < k) {φ ψ : Test Data} {δ : ℝ}
    (hτ : 0 ≤ τ) (hd : 0 < δ) (hb : ψ.Binary)
    (hψ : ψ.reject ∈ calibratedTests (centralData k) coordQ α (agreement ξ) φ.reject)
    (hg : TiltBound k φ ψ δ τ) : Improvement k α ξ φ ψ δ :=
  ⟨hd,hb,agreement_columns hψ.2.2.1,calibrated_condSimilar hk ψ hψ,
    fun a b u hu ha => (remove_tilt hd hτ a b).trans (hg a b u hu ha)⟩

/-- `eq:floor` from `lem:positive` for every allowable tilt. The witness
and constant are fixed before choosing the alternative. -/
theorem fixed_tilt (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hu : τ < min (1/2) (c/2)) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
        δ * a^2 * Real.exp (-(1-τ)*(a^2+b^2)/2) ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u := by
  obtain ⟨ψ,δ,hd,hb,hψ,hg⟩ := fixed_tilt_calibrated n hα hξ hc he hτ hu
  exact ⟨ψ,δ,improvement_of_tilt (Nat.succ_pos _) hτ.le hd hb hψ hg,hg⟩

end CLRT.Floor
