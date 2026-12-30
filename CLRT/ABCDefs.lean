module

public import CLRT.ABCData
public import CLRT.ABCMixture
public import CLRT.ABCMixedEstimate
public import CLRT.AngularMomentDefs

/-! Original variables for the three integrals of `eq:ABC`. The
outermost coordinate ξ is the offset and the next coordinate x the
angle. The last coordinate represents either the shift or the data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Kummer CLRT.AngularMixture
namespace CLRT.ABC

variable {k : ℕ} {X : Type*}

/-- The lag and angle measure with the underlying measure in the last coordinate. -/
def joint [MeasurableSpace X] (D v : ℝ) (μ : Measure X) :=
  (volume.restrict (Ioc (0:ℝ) D)).prod ((volume.restrict (Ioc (0:ℝ) v)).prod μ)

/-- Common power factors and the angular amplitude. -/
def factor (s ω : ℂ) (w : ℕ → ℝ → ℂ) (ξ x : ℝ) :=
  (ξ:ℂ)^(ω-1) * (x:ℂ)^(s-1) * amplitude s (fun m => w m ξ) x

/-- The signed gain term in `eq:ABC`, before integrating over ξ. -/
def gainTerm (ψ φ : Test (Columns k)) (s L ω : ℂ) (w : ℕ → ℝ → ℂ)
    (p : ℝ × ℝ × (Fin k → ℝ)) :=
  factor s ω w p.1 p.2.1 * (↑(signedGain ψ φ p.2.2 p.2.1):ℂ) * weightC (L-p.1) p.2.2

/-- The difference of two kernels with equal value at angle zero,
including the change of test. -/
def diffTerm (ψ φ : Test (Columns k)) (s L ω : ℂ) (w : ℕ → ℝ → ℂ)
    (y₁ d₁ y₂ d₂ : Columns k → ℝ) (p : ℝ × ℝ × Columns k) :=
  let u := p.2.2
  let q := colSq u.2
  factor s ω w p.1 p.2.1 * (↑(ψ.reject u - φ.reject u):ℂ) *
    (J (L-p.1) q (y₁ u) (d₁ u) p.2.1 - J (L-p.1) q (y₂ u) (d₂ u) p.2.1)

/-- The boundary evaluation in `eq:ABC`. -/
def yBound (n : ℕ) (α : ℝ) (u : Columns (n+2)) :=
  Y (knownCritical n α (colSq u.2)) (colSq u.2) (dStat u)

/-- The reference evaluation in `eq:ABC`. -/
def yRef (n : ℕ) (α : ℝ) (u : Columns (n+2)) := knownCritical n α (colSq u.2)

end CLRT.ABC
