module

public import CLRT.InversionCoefficient
public import CLRT.FirstOrder

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.FirstOrder
open Inversion

/-- Signed companion coordinate of the fixed-length signal in `sec:firstproof`. -/
def branch (C : Coordinates) (s : ℝ) :=
  (C.r₂ / |C.r₂|) * Real.sqrt (1-s^2)

theorem branch_continuous (C : Coordinates) : Continuous (branch C) := by
  unfold branch
  fun_prop

theorem coefficient_signal (C : Coordinates) (β : ℝ) :
    (coefficient C β).1 = signal C.r₁ C.r₂ C.r₃ C.β₀ β := by
  simp [coefficient,axisNorm,signal,Coordinates.a,Coordinates.b]

/-- The pushforward in `sec:firstproof`, truncated to a symmetric
neighborhood of zero. No regularity is required of the coefficient
density far from the null. -/
structure DensityBand (C : Coordinates) (w : ℝ → ℝ) (ε B : ℝ) (p : ℝ → ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1
  density : LocalDensity p B
  value : p 0 = |C.r₂/C.r₁| * w C.β₀
  support : ∀ s, 0 < p s → |s| < ε
  companion : ∀ β, |(coefficient C β).1| < ε →
    (coefficient C β).2 = branch C (coefficient C β).1
  change : ∀ F : ℝ × ℝ → ℝ,
    (∫ β in {β | |(coefficient C β).1| < ε}, F (coefficient C β)*w β) =
      ∫ s, F (s,branch C s)*p s

end CLRT.FirstOrder

