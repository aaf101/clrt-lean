module

public import CLRT.AxisCut
public import CLRT.AngularReduction

/-!
# The angular reduction on the X-indexed CLRT boundary

In `eq:compare` the second axis is X=A²(1−w). On the rays of Appendix
D.1 this gives X=A²−τs². It is the inverse-axis cutoff that enters
the finite angular average. Its limit is still c_*.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.Scale
open Nuisance

/-- Smallness on the actual boundary rays in Appendix D.1. -/
def AxisAngularSmall (n : ℕ) (α τ : ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun j =>
    let c := axisCut n α (A j ^ 2 - τ*s^2)
    Tavg (0 : Fin (n+2)) (A j) (μ j) (↑(τ*s^2)/(A j:ℂ)^2) c
      (↑(Real.sqrt (τ*c)*s)/(A j:ℂ))) atTop (𝓝 0)

theorem axis_angular_limit (n : ℕ) {α c₀ : ℝ} {A : ℕ → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hA : Tendsto A atTop atTop) (τ s : ℝ) :
    Tendsto (fun j => axisCut n α (A j ^ 2 - τ*s^2)) atTop (𝓝 c₀) := by
  have ht : Tendsto (fun j => A j ^ 2 - τ*s^2) atTop atTop := by
    simp only [sq,sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (hA.atTop_mul_atTop₀ hA)
  exact (axisCut_limit n hα hc₀ he).comp ht

/-- The X-indexed boundary limit implies the scale and evolution
construction of Appendices D.2–D.3. One angular law works for all s. -/
theorem axis_angular_reduction (n : ℕ) {α c₀ τ M : ℝ}
    {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hτ : 0 < τ) (ht : τ < min (1/2) (c₀/2)) (hM : 3 < M)
    (hA : Tendsto A atTop atTop) (hp : ∀ j, 0 < A j)
    (hN : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j))
    (hz : AxisAngularSmall n α τ μ A) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Prepared n τ M (μ ∘ p) (A ∘ p) := by
  let i := (0 : Fin (n+2))
  let C := Real.sqrt (c₀/τ)
  have hs : τ*C^2 = c₀ := by
    rw [show C^2 = c₀/τ from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hτ.ne']
  have hC : 1 < C := by
    have h : 1 < c₀/τ := (one_lt_div hτ).mpr (by linarith [(lt_min_iff.mp ht).2])
    exact (Real.lt_sqrt zero_le_one).mpr (by simpa using h)
  obtain ⟨p,hp',ν,hν⟩ := extract_angular i μ hp
  have ha := hA.comp hp'.tendsto_atTop
  have hb : ∀ᶠ j in atTop, Z τ (μ (p j)) * Real.exp (A (p j) ^ 2 / (2*τ)) /
      A (p j) ^ ((n+2)+4) ≤ N i (A (p j)) (μ (p j)) :=
    Eventually.of_forall fun j => hN (p j)
  refine ⟨p,hp',prepare_pde i (μs := μ ∘ p) hτ hM ha (fun j => hp (p j)) hb hν hC ?_⟩
  intro s
  have hc := axis_angular_limit n hα hc₀ he ha τ s
  rw [← hs] at hc
  exact angular_identity i (μ := μ ∘ p) hτ (zero_le_one.trans hC.le)
    (fun j => hp (p j)) ha hb hν hc s ((hz s).comp hp'.tendsto_atTop)

end CLRT.Scale
