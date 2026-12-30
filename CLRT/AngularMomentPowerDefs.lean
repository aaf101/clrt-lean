module

public import CLRT.AngularSum
public import CLRT.AngularDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite part moments in the angular expansion of `lem:flat`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace CLRT.Kummer

/-- `lem:flat`. The coefficient of degree j is integrated against this
moment on the interval ending at b. -/
def moment (s : ℂ) (b U : ℝ) (j : ℕ) :=
  finitePart s b (fun x => Complex.exp (-(U:ℂ)/2*x) * (x:ℂ)^j)

variable {s l : ℂ} {a b v ε W : ℝ} {w : ℕ → ℂ}

private theorem integrable_center (hs : -1 < s.re) (hb : 0 < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s-1) * (f x - f 0)) volume 0 b := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0:ℝ) b) isCompact_Icc
  refine finitePart_integrable (L := K) hs hb hf.continuous.continuousOn ?_
  intro x hx
  have h := hK.dist_le_mul x hx 0 (left_mem_Icc.mpr hb.le)
  simpa only [dist_eq_norm,sub_zero,Real.norm_of_nonneg hx.1] using h

private theorem finitePart_sub (hs : -1 < s.re) (hs' : s.re < 0)
    (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    finitePart s b f - finitePart s a f =
      ∫ x in a..b, (x:ℂ)^(s-1) * f x := by
  have h₀ : s-1 ≠ -1 := by
    intro h
    have he : s = 0 := by linear_combination h
    simp [he] at hs'
  have hn : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  have hc : ContinuousOn (fun x : ℝ => (x:ℂ)^(s-1)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
      (fun _ hx => Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hx.1))
  have hu : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s-1) * f x) volume a b :=
    (hc.mul hf.continuous.continuousOn).intervalIntegrable
  have ht := hc.intervalIntegrable (μ := volume)
  rw [finitePart,finitePart,add_sub_add_comm,
    intervalIntegral.integral_interval_sub_left (integrable_center hs (ha.trans_le hab) hf)
      (integrable_center hs ha hf)]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hu (ht.mul_const _), intervalIntegral.integral_mul_const,
    integral_cpow (Or.inr ⟨h₀,hn⟩),sub_add_cancel]
  ring

/-- `lem:flat`. The singular lower endpoint cancels when the upper endpoint
changes, leaving an ordinary integral over the extra segment. -/
theorem moment_sub (hs : -1 < s.re) (hs' : s.re < 0) (ha : 0 < a)
    (hab : a ≤ b) (U : ℝ) (j : ℕ) :
    moment s b U j - moment s a U j =
      ∫ x in a..b, (x:ℂ)^(s-1) * Complex.exp (-(U:ℂ)/2*x) * (x:ℂ)^j := by
  simp only [mul_assoc, moment]
  have hc : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  exact finitePart_sub hs hs' ha hab (by fun_prop)

/-- `lem:flat`. Each moment is continuous as the positive upper endpoint moves. -/
theorem moment_continuous (hs : -1 < s.re) (hs' : s.re < 0) (U : ℝ) (j : ℕ) :
    ContinuousOn (fun b => moment s b U j) (Ioi (0:ℝ)) := by
  intro b hb
  have hb' : 0 < b := hb
  let a := b/2
  have ha : 0 < a := half_pos hb'
  have hab : a < b := half_lt_self hb'
  have hb₁ : b < b+1 := by linarith
  have hc : ContinuousOn (fun x : ℝ => (x:ℂ)^(s-1) *
      Complex.exp (-(U:ℂ)/2*x) * (x:ℂ)^j) (uIcc a (b+1)) := by
    rw [uIcc_of_le (hab.trans hb₁).le]
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop)
    exact Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
      (fun _ hx => Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hx.1))
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (hc.intervalIntegrable (μ := volume)) (left_mem_uIcc (a := a) (b := b+1))
  rw [uIcc_of_le (hab.trans hb₁).le] at hi
  apply ContinuousAt.continuousWithinAt
  refine ContinuousOn.continuousAt ?_ (Icc_mem_nhds hab hb₁)
  refine (hi.add (continuousOn_const (c := moment s a U j))).congr ?_
  intro x hx
  exact eq_add_of_sub_eq (moment_sub hs hs' ha hx.1 U j)

/-- `lem:flat`. Integrating the analytic angular density against the
finite part gives the series of individual coefficient moments. -/
theorem density_moment_hasSum (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hs : ‖s+1/2‖ ≤ 1) (hl : 0 < l.re) (c : ℂ)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) (hs₀ : -1 < s.re) (U : ℝ) :
    HasSum (fun j => B s l c w j * moment s (v*l.re) U j)
      (finitePart s (v*l.re) (fun x => Complex.exp (-(U:ℂ)/2*x) * density s l c w x)) := by
  have he : 0 < 1+Real.exp ε := by positivity
  obtain ⟨v',hvv',hv'⟩ := exists_between ((lt_div_iff₀ he).mpr ht)
  let R := v'*‖l‖
  have hR : v*l.re < R :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hvv' (Complex.re_le_norm l) hv.le
      (hl.trans_le (Complex.re_le_norm l))
  have hR' := (mul_pos hv hl).trans hR
  have hh := (density_regular (hv.trans hvv') ((lt_div_iff₀ he).mp hv') hs
    (Complex.ne_zero_of_re_pos hl) c hw).2
  have hu := (hh R (by
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hR'.le])).1
  have hp : AnalyticOnNhd ℂ (fun x => Complex.exp (-(U:ℂ)/2*x)) (closedBall (0:ℂ) R) :=
    fun _ _ => (analyticAt_const.mul analyticAt_id).cexp
  have hb (j : ℕ) (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) :
      ‖B s l c w j * x^j‖ ≤ ‖B s l c w j * (R:ℂ)^j‖ := by
    rw [norm_mul,norm_pow,norm_mul,norm_pow,Complex.norm_of_nonneg hR'.le]
    rw [mem_closedBall,dist_zero_right] at hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx j) (norm_nonneg _)
  refine (finitePart_hasSum_mul (f := fun j x => B s l c w j * x^j) (g := density s l c w)
    hs₀ (mul_pos hv hl) hR hp (fun _ _ _ => analyticAt_const.mul (analyticAt_id.pow _))
    hu hb (fun x hx => (hh x hx).1.of_norm.hasSum)).congr_fun ?_
  intro j
  rw [moment, ← finitePart_const_mul]
  congr 1
  funext x
  ring

end CLRT.Kummer
