module

public import CLRT.AngularRay
import CLRT.SectorContourDefs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The even series removes the square root from the kernel of
`lem:angular`. This permits complex trial cutoffs. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

private def evenCosh (x : ℂ) := ∑' j : ℕ, x^j / ((2*j).factorial:ℂ)

private theorem evenCosh_analytic (x : ℂ) : AnalyticAt ℂ evenCosh x := by
  let R := ‖x‖+1
  have hx : x ∈ ball (0:ℂ) R := by simp [R]
  apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds hx)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j y => y^j / ((2*j).factorial:ℂ)) (Real.summable_pow_div_factorial R)
    (fun _ => by fun_prop) isOpen_ball ?_
  intro j y hy
  rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [mem_ball,dist_zero_right] at hy
  have hR : 0 < R := (norm_nonneg _).trans_lt hy
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hy.le _)
    (by positivity) (by exact_mod_cast Nat.factorial_le (show j ≤ 2*j by omega))

private theorem kernel_formula (l c : ℂ) (U : ℝ) (x : ℂ) :
    kernel l c U x = Complex.exp (l*(c-U)*x/2) * evenCosh (l^2 * (c*U*x*(1-x))) := by
  rw [kernel, ← (Complex.hasSum_cosh (l * Complex.sqrt (c*U*x*(1-x)))).tsum_eq]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_mul,mul_pow l,Sector.sqrt_sq]

/-- `lem:angular`. Analytic dependence along any analytic curve in the
scale, trial cutoff and argument, at fixed U. -/
theorem kernel_analytic {l c x : ℂ → ℂ} {a : ℂ} (U : ℝ)
    (hl : AnalyticAt ℂ l a) (hc : AnalyticAt ℂ c a) (hx : AnalyticAt ℂ x a) :
    AnalyticAt ℂ (fun y => kernel (l y) (c y) U (x y)) a := by
  simp_rw [kernel_formula]
  refine AnalyticAt.mul ?_ ?_
  · exact (((hl.mul (hc.sub analyticAt_const)).mul hx).div_const).cexp
  · exact (evenCosh_analytic _).comp (f := fun y => l y ^ 2 * (c y * U * x y * (1-x y)))
      ((hl.pow _).mul (((hc.mul analyticAt_const).mul hx).mul (analyticAt_const.sub hx)))

/-- `lem:angular`. Joint continuity also holds when the square root is
evaluated on its cut, since the entire series depends only on its square. -/
theorem kernel_continuousOn {X : Type*} [TopologicalSpace X] {D : Set X}
    {l c x : X → ℂ} {U : X → ℝ} (hl : ContinuousOn l D) (hc : ContinuousOn c D)
    (hU : ContinuousOn U D) (hx : ContinuousOn x D) :
    ContinuousOn (fun y => kernel (l y) (c y) (U y) (x y)) D := by
  simp_rw [kernel_formula]
  have h : Continuous evenCosh :=
    continuous_iff_continuousAt.mpr (fun y => (evenCosh_analytic y).continuousAt)
  fun_prop

/-- `lem:angular`. On the real interval the finite part agrees with
the expression in terms of the sign-mixture kernel. -/
theorem angularIntegral_real (s l : ℂ) (w : ℕ → ℂ) {c U v : ℝ}
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hv : v ∈ Icc (0:ℝ) 1) :
    angularIntegral s l c w v U =
      finitePart s v (fun x => amplitude s w x * AngularMixture.KC l x c U) := by
  have h₀ := kernel_real l hc hU (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  simp only [angularIntegral,finitePart,h₀]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hv.1]
  intro x hx
  simp only [kernel_real l hc hU (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans hv.2⟩)]

end CLRT.Kummer
