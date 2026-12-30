module

public import CLRT.SectorBasic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

open Complex
namespace CLRT.Sector

/-- Rotated square-root chart on the closed lower half-plane. -/
def low (T : ℂ) : ℂ := Complex.sqrt (-I) * Complex.sqrt (I*T)

/-- Rotated square-root chart on the closed upper half-plane. -/
def high (U : ℂ) : ℂ := Complex.sqrt I * Complex.sqrt (-I*U)

/-- The middle integrand in `eq:continuation-sectors` after setting T = x². -/
def middle (n : ℕ) (g : ℂ → ℂ) (z w T : ℂ) : ℂ :=
  Complex.exp (-(z^2)*T/2) * (high (1-T))^(n+1) * g (w^2*(1-T)) / (2 * low T)

/-- The complex line integral from a to b. -/
def line (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, (b-a)*f (a+t*(b-a))


/-- Edge x = p t, starting at x = 0. -/
def firstEdge (n : ℕ) (g : ℂ → ℂ) (z w p : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1/2, p * (Complex.exp (-(z^2)*(p*t)^2/2) *
    (Complex.sqrt (1-(p*t)^2))^(n+1) * g (w^2*(1-(p*t)^2)))

/-- Edge y = e t, parametrized from the endpoint y = 0.
The reversed orientation cancels the minus sign from dx = −y dy/x. -/
def lastEdge (n : ℕ) (g : ℂ → ℂ) (z w e : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1/2, e * (Complex.exp (-(z^2)*(1-(e*t)^2)/2) *
    (e*t)^(n+2) * g (w^2*(e*t)^2) / Complex.sqrt (1-(e*t)^2))

theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem low_sq (z : ℂ) : low z ^ 2 = z := by
  rw [low,mul_pow,sqrt_sq,sqrt_sq,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

theorem high_sq (z : ℂ) : high z ^ 2 = z := by
  rw [high,mul_pow,sqrt_sq,sqrt_sq,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]

end CLRT.Sector
