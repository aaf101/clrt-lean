module

public import CLRT.ABCDefs
public import CLRT.ABCAmplitudeDefs
public import CLRT.CriticalVolterra

/-! Normalization at the angular exponent minus one in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra
namespace CLRT.ABC

/-- The regularized angular integral, including the endpoint term. -/
def renorm (s : ℂ) (v : ℝ) (f : ℝ → ℂ) :=
  (v:ℂ)^(s+1) * f 0 + (s+1) * ∫ x in Ioc (0:ℝ) v, (x:ℂ)^s * (f x-f 0)

/-- Difference of the two boundary evaluations divided by the angle.
At zero take the angular derivative. -/
def boundarySlope (l : ℂ) (q c d x : ℝ) :=
  if x = 0 then
    Complex.exp (l*q/2)*(l/2)*(d+(1+l*q)*((Y c q d:ℂ)-c))
  else
    (J l q (Y c q d) d x - J l q c 0 x) / (x:ℂ)

/-- Lag integral at one angle, with its removable value at zero. -/
def W (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (z : ℂ) (q c d x : ℝ) :=
  ∫ ξ in Ioc (0:ℝ) D, (ξ:ℂ)^(exponent ν z-1) * A s w z ξ x * boundarySlope (z-ξ) q c d x

/-- Right side of the normalized identity, across the limiting scale. -/
def criticalRight (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (s : ℂ → ℂ)
    (w : ℂ → ℕ → ℝ → ℂ) (ν D v : ℝ) (z : ℂ) :=
  ∫ p, (↑(ψ.reject p - φ.reject p):ℂ) * renorm (s z) v
    (W s w ν D z (colSq p.2) (knownCritical n α (colSq p.2)) (dStat p)) ∂columnsLaw 0 0

theorem renorm_endpoint (v : ℝ) (f : ℝ → ℂ) : renorm (-1) v f = f 0 := by
  simp [renorm]

theorem boundarySlope_zero (l : ℂ) (q c d : ℝ) :
    boundarySlope l q c d 0 =
      Complex.exp (l*q/2)*(l/2)*(d+(1+l*q)*((Y c q d:ℂ)-c)) := by simp [boundarySlope]

end CLRT.ABC
