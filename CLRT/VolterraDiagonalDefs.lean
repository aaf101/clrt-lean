module

public import CLRT.KummerParameter
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra
open Kummer

/-- `eq:volterra`. Divided difference continuing the zeroth diagonal
at its zero. -/
def D (s L c η : ℂ) := -dslope (fun y : ℂ => M s ((L-y)*c/2)) 0 η

/-- `eq:volterra`. At zero the diagonal is the argument derivative
times half the limiting cutoff. -/
theorem D_zero (s L c : ℂ) :
    D s L c 0 = c/2 * deriv (M s) (L*c/2) := by
  have h := ((((hasDerivAt_id' (0:ℂ)).const_sub L).mul_const c).div_const 2)
  have he := ((entire_x s _).hasDerivAt.comp 0 h).deriv
  rw [Function.comp_def] at he
  rw [D, dslope_same, he, sub_zero]
  ring

/-- `eq:volterra`. Exact difference at arbitrary parameters. -/
theorem D_mul (s L c η : ℂ) :
    η * D s L c η = M s (L*c/2) - M s ((L-η)*c/2) := by
  have h := sub_smul_dslope (fun y : ℂ => M s ((L-y)*c/2)) 0 η
  simp only [smul_eq_mul,sub_zero] at h
  rw [D,mul_neg,h,neg_sub]

/-- `eq:volterra`. Factoring out the scale difference at a Kummer zero. -/
theorem D_factor {s L c : ℂ} (h : M s (L*c/2) = 0) (η : ℂ) :
    M s ((L-η)*c/2) = -η * D s L c η := by
  rw [neg_mul,D_mul,h,zero_sub,neg_neg]

/-- `eq:volterra`. The continued zeroth diagonal is negative on the
whole real interval, including the point at which it is defined by
a derivative. -/
theorem D_neg {s L c η : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0) (hc : 0 < c)
    (hη : η ∈ Icc 0 L) (h : M s ↑(L*c/2) = 0) : (D s L c η).re < 0 := by
  rcases hη.1.eq_or_lt with h₀|h₀
  · subst η
    have hL := hη.2
    have hd := derivative_neg hs (show 0 ≤ L*c/2 by positivity)
    push_cast at hd
    rw [Complex.ofReal_zero,D_zero,
      show (c:ℂ)/2 = ((c/2:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hd
  · have hp := lower_scale hs hc h₀ hη.2 h
    push_cast at hp h
    rw [D_factor h,neg_mul,Complex.neg_re,Complex.re_ofReal_mul] at hp
    exact neg_of_mul_neg_right (neg_pos.mp hp) h₀.le

/-- `eq:volterra`. For fixed parameters the scalar continuation is
analytic even at zero scale difference. -/
theorem D_analytic (s L c η : ℂ) : AnalyticAt ℂ (D s L c) η := by
  have h : AnalyticAt ℂ (fun y : ℂ => M s ((L-y)*c/2)) η :=
    analytic_M analyticAt_const (by fun_prop)
  exact (h.dslope 0).neg

end CLRT.Volterra
