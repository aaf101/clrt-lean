module

public import CLRT.AnnulusCriticalQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform expansions of the scaled critical Gaussian averages in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

namespace Critical

open Conditional (gaussian)

def scaled (f : ℝ → ℝ) (B l r : ℝ) := taper (B*l) r * f (r/B)

def heatScale (n m : ℕ) (f : ℝ → ℝ) (B l x : ℝ) :=
  (B*x)^m * iteratedDeriv m (heat n (scaled f B l)) (B*x)

def HeatSeries (n J m : ℕ) : Prop :=
  ∃ A : ℕ → (ℝ → ℝ) → ℝ → ℝ,
    (∀ j f, RegularProfile (n+1) f → RegularProfile (n+1) (A j f)) ∧
    (∀ f, RegularProfile (n+1) f → ∀ x : ℝ,
      (m = 0 → A 0 f x = f x) ∧ (m = 1 → A 0 f x = x*deriv f x)) ∧
    ∀ f, RegularProfile (n+1) f → ∃ C : ℝ, 0 < C ∧
      ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |heatScale n m f B l x -
        ∑ i ∈ Finset.range (J+1), (1/(B*x)^2)^i * A i f x| * x^(n+1) ≤
        C*(1/(B*x)^2)^(J+1)

end Critical
end CLRT.Annulus

