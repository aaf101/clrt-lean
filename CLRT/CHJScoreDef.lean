module

public import CLRT.FirstAverage

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CLRT.CHJ
open FirstOrder Inversion
variable {k : ℕ}

/-- Appendix `sec:chjproof`. The normalized coefficient associated with
this frame is (β, 1-δβ) divided by its length. -/
def prior (δ : ℝ) : Coordinates := ⟨0, 1, 1, -δ, one_ne_zero, one_ne_zero⟩

/-- Appendix `sec:chjproof`. Independent standard normal coefficient and
uniform direction. The common signal length enters the score separately. -/
def mix (k : ℕ) := (gaussianReal 0 1).prod (directions k)

instance (k : ℕ) : IsProbabilityMeasure (mix k) := by unfold mix; infer_instance

/-- Appendix `sec:chjproof`. Exponent at unit signal length. -/
def exponent (δ : ℝ) (y : Columns k) (p : ℝ × (Fin k → ℝ)) :=
  let v := coefficient (prior δ) p.1
  colDot p.2 (fitColumn y.1 y.2 v.1 v.2)

/-- Appendix `sec:chjproof`. Mixture likelihood ratio without the
common factor exp(-R²/2). -/
def score (δ R : ℝ) (y : Columns k) :=
  ∫ p, Real.exp (R * exponent δ y p) ∂mix k

/-- Appendix `sec:chjproof`. Scaled log of the mixture score. -/
def logScore (δ R : ℝ) (y : Columns k) := Real.log (score δ R y) / R

/-- Appendix `sec:chjproof`. Square root of the larger Gram eigenvalue. -/
def limitScore (y : Columns k) :=
  Real.sqrt (gramPlus (colSq y.1) (colSq y.2) (colDot y.1 y.2))

/-- Appendix `sec:chjproof`. Average power for the fixed-radius weights. -/
abbrev WAP (δ : ℝ) (ψ : Test (Columns k)) (R : ℝ) :=
  fixedWAP (prior δ) (gaussianPDFReal 0 1) ψ R

end CLRT.CHJ
