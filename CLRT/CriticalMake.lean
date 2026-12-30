module

public import CLRT.CriticalTermDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Representing both sides of `eq:ABC` by the three positive kernels. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.ABC CLRT.Singularity
namespace CLRT.Critical

variable {X : Type} [MeasurableSpace X] {s f : ℂ → ℂ} {ν v r b M δ P₀ N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ}

structure Layout (X : Type) [MeasurableSpace X] (v : ℝ) where
  μ : Measure X
  finite : SFinite μ
  P : X → ℝ → ℝ
  W : X → ℝ → ℝ
  d : X → ℝ
  B : Set X
  J : Set (X × ℝ)
  cut : ∀ p, d p ∈ Ioc 0 v
  outside : ∀ p ∈ Bᶜ, d p = v
  measurable_d : Measurable d
  measurable_B : MeasurableSet B
  measurable_J : MeasurableSet J
  paths : ∀ᵐ p ∂μ, ∀ x, (p,x) ∈ J ↔ x ∈ Ioc (d p) v
  weight : Measurable (Function.uncurry W)
  positive_W : ∀ p ∈ B, 0 ≤ W p 0
  positive_L : ∀ p ∈ J, 0 ≤ W p.1 p.2
  positive_P : ∀ p ∈ B, 0 < P p 0
  positive_Q : ∀ p ∈ J, 0 < P p.1 p.2

namespace Layout

variable (L : Layout X v)

def Large (δ N : ℝ) : Prop :=
  (∀ p ∈ L.B, N ≤ L.P p 0 ∧ Real.exp (-δ*L.P p 0) ≤ L.d p) ∧
  ∀ p ∈ L.J, N ≤ L.P p.1 p.2 ∧ p.2 ∈ Ioc (0:ℝ) v ∧ Real.exp (-δ*L.P p.1 p.2) ≤ p.2

def value (K : ℂ → ℝ → ℝ → ℂ) (p : X) (z : ℂ) (x : ℝ) :=
  (L.W p x:ℂ) * K z (L.P p x) x

end Layout
end CLRT.Critical
