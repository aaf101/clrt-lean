module
public import CLRT.SignedDensitySwap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed-coordinate box transfers and uniform averages in eq:swap. -/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.SignedDensity
open Conditional (gaussian)
open CalDerivative (density density_pos density_meas)


variable {n : ℕ} {α δ : ℝ} {E : Set Chart}



variable {I : Set ℝ} {U V : Set (ℝ × ℝ)} {ξ V₀ : ℝ}

theorem mixture_meas (n : ℕ) (μ : FinitePrior Alt) : Measurable (mixAt n μ) := by
  have hs := sphereF_measurable (0:Fin (n+2))
  unfold mixAt Bdiff likelihoodDiff kernel
  fun_prop

theorem mixture_int (n : ℕ) (μ : FinitePrior Alt) :
    Integrable (mixAt n μ) (centralData (n+2)) := by
  let W : Lp ℝ 1 (centralData (n+2)) :=
    ∑ i, μ.weight i • (kernel_conditions (0:Fin (n+2))).weights i
  exact ((Lp.memLp W).integrable le_rfl).congr (mixAt_ae n μ)

theorem Box.uniform_mixture (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E) (μ : FinitePrior Alt)
    (hV : 0 < V₀) :
    let W : Lp ℝ 1 (centralData (n+2)) :=
      ∑ i, μ.weight i • (kernel_conditions (0:Fin (n+2))).weights i
    (∫ p, (h.transfer hα).reject p * W p ∂centralData (n+2)) / (δ*V₀) =
      (∫ r in E, mixAt n μ (fold n α r)) / V₀ := by
  intro W
  have he : (∫ p, (h.transfer hα).reject p * W p ∂centralData (n+2)) =
      ∫ p, (h.transfer hα).reject p * mixAt n μ p ∂centralData (n+2) :=
    integral_congr_ae ((EventuallyEq.rfl (f:=(h.transfer hα).reject)).mul (mixAt_ae n μ))
  rw [he,h.uniform hα (mixture_meas n μ) (mixture_int n μ)]
  have hp := h.pos
  field_simp

/-- Equation (swap), with the uniform averages over the two prescribed signed boxes
and the objective for the actual feasible class of tests. -/
theorem swap (hα : α ∈ Ioo (0:ℝ) 1) (h : Pair n α ξ δ V₀ I U V) (μ : FinitePrior Alt) :
    (∫ r in I ×ˢ U, mixAt n μ (fold n α r)) / V₀ -
    (∫ r in I ×ˢ V, mixAt n μ (fold n α r)) / V₀ ≤
    momentObjective (centralData (n+2))
      (calibratedTests (centralData (n+2)) coordQ α (agreement ξ) (knownRule n hα).reject)
      (knownRule n hα).reject (kernel_conditions (0:Fin (n+2))).weights μ / (δ * V₀) := by
  have hφ := calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ)
  rw [← h.accept.uniform_mixture hα μ h.pos, ← h.reject.uniform_mixture hα μ h.pos]
  exact (h.swap hα).average_upper hφ (kernel_conditions (0:Fin (n+2))).weights μ
    (mul_pos h.accept.pos h.pos)

end CLRT.SignedDensity

