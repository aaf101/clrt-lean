module

public import CLRT.UpperUniformLoss
public import CLRT.UpperRatioMoment

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Upper
open Rates FirstOrder

/-- `sec:logproof`. The individual gain moments on each band are
uniform over feasible tests. Nonnegative power differences ensure
that no component can cancel a contribution from a different test. -/
theorem ratio_uniform (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ ψ, feasible C n hα ψ → ∀ r ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) (1/4),
      IntegrableOn (fun x => profileGain ψ (clrtLevel n hα).1 x * Real.exp (c * energy x))
        (band (n+2) r)) :
    RatioMoment C n hα := by
  intro r hr c hc
  refine uniform_integrals (volume.restrict (band (n+2) r))
    (fun ψ x => profileGain ψ (clrtLevel n hα).1 x * Real.exp (c * energy x))
    (fun ψ hψ => h ψ hψ r hr c hc) ?_
  intro ψ hψ j x
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (component_le_gain (columnsLaw (x.2 • x.1) x.1)
    ψ (clrtLevel n hα).1 (fun i => profile_nonneg (hψ i) x) j) (Real.exp_pos _).le

end CLRT.Upper
