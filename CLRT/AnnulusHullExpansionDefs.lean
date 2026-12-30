module

public import CLRT.AnnulusHullTriangular
public import CLRT.AnnulusSelection
public import CLRT.AnnulusProfileClip
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expansion input for finite convolution in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)

/-- `sec:rapid`, F.2. A single boundary difference has a finite expansion
in squared inverse scale and in the angular variable. -/
structure ExpansionFamily (J : ℕ) (z : ℝ)
    (A : ℝ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)
    (G : ℝ → ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ) : Prop where
  diff : ∀ a j l, Differential (G a j l)
  lead : ∀ a j f x, G a (j+1) 0 f x = coeff z (j+1) a * f x
  estimate : ∀ a, 0 ≤ a → ∀ f, RegularBump f → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ B : ℝ in atTop, ∀ x ∈ Icc (1/2:ℝ) 3, ∀ w ∈ Icc (0:ℝ) (1/16),
    |A a f B x w - ∑ j ∈ range J, w^(j+1) *
      (∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l f x)| ≤
      C*((1/B^2)^(J+1) + w^(J+1))

end CLRT.Annulus
