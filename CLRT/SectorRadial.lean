module

public import CLRT.ResidualCDF
public import CLRT.EllipsoidReal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric
namespace CLRT.Sector

/-- The entire factor of the radial CDF in `lem:exact`, in the squared semiaxis. -/
def g (n : ℕ) (x : ℂ) := ∫ d in Icc (0:ℝ) 1, Complex.exp ((1-x)*((d:ℂ)/2)) ∂chiSqLaw (n+1)

theorem radial_eq (n : ℕ) (w : ℂ) : radialCDF n w = w^(n+1) * g n (w^2) := rfl

theorem g_analytic (n : ℕ) (w : ℂ) : AnalyticAt ℂ (g n) w := by
  let f : ℂ → ℝ → ℂ := fun z x => Complex.exp ((1-z)*((x:ℂ)/2))
  have h : AnalyticOnNhd ℂ (fun z => ∫ x in Icc (0:ℝ) 1, f z x ∂chiSqLaw (n+1)) univ := by
    apply analytic_integral_on isOpen_univ
    · intro z
      exact (show Continuous (f z) by unfold f; fun_prop).aestronglyMeasurable
    · intro x
      exact (show Differentiable ℂ (fun z => f z x) by unfold f; fun_prop).differentiableOn
    · intro z _
      have hc : Continuous (fun p : ℂ × ℝ => f p.1 p.2) := by unfold f; fun_prop
      obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
        (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨fun _ => C,integrable_const _,closedBall z 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact fun y hy => hC (y,x) ⟨hy,hx⟩
  exact h w (mem_univ _)

end CLRT.Sector
