module

public import CLRT.Evolution

/-!
# Logarithmic time and the weighted heat equation

Appendix D.4, `eq:profile`. After conjugation by exp(y²/2) the
spatial generator is symmetric for the Gaussian weight. We require the
growth bound only at sufficiently negative times so that translating
time in either direction preserves it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Scale

/-- `eq:gaussian-transform` in logarithmic time and conjugated coordinates. -/
def logProfile (f : ℂ × ℂ → ℂ) (s y : ℝ) : ℝ :=
  Real.exp (y^2/2) * Nuisance.realPart f (Real.exp s) y

/-- The real equation used for the spectral argument in `eq:profile`. -/
structure Flow (C M : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (fun p : ℝ × ℝ => F p.1 p.2)
  continuousTime : Continuous (fun p : ℝ × ℝ => deriv (fun s => F s p.2) p.1)
  continuousSpace : Continuous (fun p : ℝ × ℝ => deriv (F p.1) p.2)
  continuousSecond : Continuous (fun p : ℝ × ℝ => deriv (deriv (F p.1)) p.2)
  space : ∀ s, ContDiff ℝ 2 (F s)
  time : ∀ y, Differentiable ℝ (fun s => F s y)
  equation : ∀ s y, 2 * deriv (fun t => F t y) s =
    deriv (deriv (F s)) y - y * deriv (F s) y - F s y
  left : ∀ s, deriv (F s) 0 = 0
  right : ∀ s, F s C = 0
  growth : ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℝ in atBot, ∀ y ∈ Icc 0 C,
    |F s y| ≤ K * Real.exp (-(M/2)*s)

end CLRT.Scale
