module

public import CLRT.ABCProfile
public import CLRT.ABCDefs

/-! The gain-side integrand after integrating in the lag in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.AngularMixture
namespace CLRT.ABC

/-- Retained arguments for `lem:singularity`. -/
def keepAt (v δ R P x : ℝ) : Prop :=
  x ∈ Ioc 0 v ∧ R ≤ P ∧ Real.exp (-δ*P) ≤ x

variable {k : ℕ}

def gainLaw (k : ℕ) (v : ℝ) : Measure ((Fin k → ℝ) × ℝ) :=
  volume.prod (volume.restrict (Ioc 0 v))

def gainFactor (ψ φ : Test (Columns k)) (p : (Fin k → ℝ) × ℝ) :=
  signedGain ψ φ p.1 p.2 / p.2

def gainSide (ψ φ : Test (Columns k)) (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ)
    (p : (Fin k → ℝ) × ℝ) (z : ℂ) :=
  (gainFactor ψ φ p : ℂ) * (p.2:ℂ)^(s z) * K z (Q p.1) p.2

def gainKeep (k : ℕ) (v δ R : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | keepAt v δ R (Q p.1) p.2}

end CLRT.ABC
