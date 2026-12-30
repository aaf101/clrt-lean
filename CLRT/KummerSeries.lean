module

public import CLRT.KummerSeriesBound
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FunProp

/-!
# Analytic dependence of the Kummer series

Joint uniform convergence on bounded sets gives continuity. The same
majorant on a neighborhood of each point applies when the parameter
and argument move along arbitrary analytic curves.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace CLRT.Kummer

private theorem coefficient_entire (j : ℕ) : Differentiable ℂ (fun s => coeff s j) :=
  (ascPochhammer ℂ j).differentiable.div_const _

/-- `lem:angular`. Joint continuity in the two complex variables. -/
theorem continuous_M : Continuous (Function.uncurry M) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h (N : ℕ) : Continuous (fun y : ℂ × ℂ => ∑ j ∈ Finset.range N, coeff y.1 j * y.2^j) :=
    continuous_finsetSum _ (fun j _ =>
      ((coefficient_entire j).continuous.comp continuous_fst).mul (continuous_snd.pow _))
  have hc := (uniform_M (‖p.1‖+1) (‖p.2‖+1)).continuousOn
    (Eventually.frequently (Eventually.of_forall (fun N => (h N).continuousOn)))
  apply hc.continuousAt
  exact inter_mem ((continuous_fst.norm.tendsto p).eventually (ge_mem_nhds (lt_add_one _)))
    ((continuous_snd.norm.tendsto p).eventually (ge_mem_nhds (lt_add_one _)))

/-- `lem:angular`. Both inputs may vary along arbitrary analytic curves. -/
theorem analytic_M {s x : ℂ → ℂ} {z : ℂ} (hs : AnalyticAt ℂ s z) (hx : AnalyticAt ℂ x z) :
    AnalyticAt ℂ (fun w => M (s w) (x w)) z := by
  let S := ‖s z‖ + 1
  let X := ‖x z‖ + 1
  have hb : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ s w ∧ AnalyticAt ℂ x w ∧ ‖s w‖ ≤ S ∧ ‖x w‖ ≤ X :=
    hs.eventually_analyticAt.and (hx.eventually_analyticAt.and
      ((hs.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _))).and
        (hx.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hb
  have hs' : DifferentiableOn ℂ s (ball z r) :=
    fun _ hw => (h hw).1.differentiableAt.differentiableWithinAt
  have hx' : DifferentiableOn ℂ x (ball z r) :=
    fun _ hw => (h hw).2.1.differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ (fun w => M (s w) (x w)) (ball z r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F := fun j w => coeff (s w) j * x w ^ j)
      (Real.summable_pow_div_factorial ((1+2*S)*X))
      (fun j => ((coefficient_entire j).comp_differentiableOn hs').mul (hx'.pow j))
      isOpen_ball (fun j _ hw => term_bound (h hw).2.2.1 (h hw).2.2.2 j)
  exact hd.analyticOnNhd isOpen_ball z (mem_ball_self hr)

/-- `lem:angular`. Entire dependence on the parameter. -/
theorem entire_s (x : ℂ) : Differentiable ℂ (fun s => M s x) :=
  fun z => (analytic_M (z := z) analyticAt_id (analyticAt_const (v := x))).differentiableAt

/-- `lem:angular`. Entire dependence on the argument. -/
theorem entire_x (s : ℂ) : Differentiable ℂ (M s) :=
  fun z => (analytic_M (z := z) (analyticAt_const (v := s)) analyticAt_id).differentiableAt

end CLRT.Kummer
