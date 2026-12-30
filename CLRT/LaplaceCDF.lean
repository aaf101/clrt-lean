module

public import CLRT.LaplaceIntegral
public import CLRT.LaplaceBetaMoment
public import CLRT.ResidualCDF
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Laplace

/-- The one-dimensional chi-square CDF in the slit plane. -/
def G (z : ℂ) := radialCDF 0 (Complex.sqrt z)

open scoped ComplexOrder in
theorem G_real {c : ℝ} (hc : 0 < c) :
    G c = ↑((chiSqLaw 1).real (Iic c)) := by
  rw [G,Complex.sqrt_of_nonneg (by exact_mod_cast hc.le),Complex.ofReal_re,
    radialCDF_real _ (Real.sqrt_pos.mpr hc),Real.sq_sqrt hc.le]

open scoped ComplexOrder in
theorem G_deriv {c : ℝ} (hc : 0 < c) :
    0 < (deriv G c).re := by
  have h := ((radialCDF_analytic 0 _).differentiableAt.hasDerivAt.comp (c:ℂ)
    (Complex.hasDerivAt_sqrt (Complex.ofReal_mem_slitPlane.mpr hc)))
  have he : (c:ℂ)^(-(1:ℂ)/2) = (Complex.sqrt c)⁻¹ := by
    rw [neg_div,Complex.cpow_neg,one_div,Complex.sqrt]
  change 0 < (deriv (radialCDF 0 ∘ Complex.sqrt) c).re
  rw [h.deriv, he, Complex.sqrt_of_nonneg (by exact_mod_cast hc.le),Complex.ofReal_re,
    radialCDF_deriv_real 0 (Real.sqrt_pos.mpr hc),← Complex.ofReal_inv,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos (radialCDF_deriv_pos 0 (Real.sqrt_pos.mpr hc)) (by positivity)



private theorem sqrt_analytic : AnalyticOnNhd ℂ Complex.sqrt Complex.slitPlane :=
  Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane

theorem G_analytic : AnalyticOnNhd ℂ G Complex.slitPlane :=
  fun _ hz => (radialCDF_analytic 0 _).comp (sqrt_analytic _ hz)

/-- `lem:cal`. Splitting the two square roots keeps both arguments
in the slit plane even when the product crosses the cut. -/
def kernel (c r : ℂ) (u : ℝ) := radialCDF 0 (Complex.sqrt c * Complex.sqrt (1-r*u))

private theorem slit {r : ℂ} {u : ℝ} (hr : r ∈ ball (0:ℂ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    1-r*u ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu.2).trans_lt (by simpa using hr)


theorem kernel_continuous :
    ContinuousOn (fun p : (ℂ × ℂ) × ℝ => kernel p.1.1 p.1.2 p.2)
      ((Complex.slitPlane ×ˢ ball (0:ℂ) 1) ×ˢ Icc (0:ℝ) 1) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  refine (radialCDF_analytic 0 _).continuousAt.comp (f := fun z : (ℂ × ℂ) × ℝ =>
    Complex.sqrt z.1.1 * Complex.sqrt (1-z.1.2*z.2)) ?_
  exact ((sqrt_analytic _ hp.1.1).continuousAt.comp (f := fun z : (ℂ × ℂ) × ℝ =>
    z.1.1) (by fun_prop)).mul ((sqrt_analytic _ (slit hp.1.2 hp.2)).continuousAt.comp
    (f := fun z : (ℂ × ℂ) × ℝ => 1-z.1.2*z.2) (by fun_prop))

theorem kernel_regular {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Regular Complex.slitPlane (ball 0 1) (fun c r => kernel c r u) := by
  refine ⟨Complex.isOpen_slitPlane,isOpen_ball,kernel_continuous.comp
    (f := fun p => (p,u)) (by fun_prop) (fun _ hp => ⟨hp,hu⟩),?_,?_⟩
  · intro r _ c hc
    exact (radialCDF_analytic 0 _).comp ((sqrt_analytic c hc).mul analyticAt_const)
  · intro c _ r hr
    have h : AnalyticAt ℂ (fun z : ℂ => 1-z*u) r := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
    exact (radialCDF_analytic 0 _).comp (analyticAt_const.mul ((sqrt_analytic _ (slit hr hu)).comp (f := fun z : ℂ => 1-z*u) h))


open scoped ComplexOrder in
theorem kernel_real {c r u : ℝ} (hc : 0 < c) (hr : r < 1) (hu : u ∈ Icc (0:ℝ) 1) :
    kernel c r u = ↑((chiSqLaw 1).real (Iic (c*(1-r*u)))) := by
  have hp : 0 < 1-r*u := by
    rcases hu.1.eq_or_lt with h|h
    · rw [← h,mul_zero,sub_zero]; exact zero_lt_one
    · exact sub_pos.mpr ((mul_lt_of_lt_one_left h hr).trans_le hu.2)
  rw [kernel,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.sqrt_of_nonneg (by exact_mod_cast hc.le),Complex.ofReal_re,
    Complex.sqrt_of_nonneg (by exact_mod_cast hp.le),Complex.ofReal_re,
    ← Complex.ofReal_mul,radialCDF_real 0 (mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hp)),
    mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hp.le]

theorem kernel_zero (c : ℂ) (u : ℝ) : kernel c 0 u = G c := by
  simp [kernel,G]


theorem kernel_deriv {c u : ℝ} (hc : 0 < c) (hu : u ∈ Icc (0:ℝ) 1) :
    deriv (fun z => kernel c z u) 0 = (u:ℂ) * (-(c:ℂ)*deriv G c) := by
  have hf := ((kernel_regular hu).right _ (Complex.ofReal_mem_slitPlane.mpr hc) _
    (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
  have hg := (G_analytic _ (Complex.ofReal_mem_slitPlane.mpr hc)).differentiableAt.hasDerivAt
  have h : HasDerivAt (fun z : ℂ => c * (1-z*(u:ℂ))) ((c:ℂ) * -(u:ℂ)) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℂ)).mul_const (u:ℂ)).const_sub 1).const_mul (c:ℂ))
  have hg' : HasDerivAt G (deriv G ↑c) ((c:ℂ) * (1-0*(u:ℂ))) := by simpa using hg
  have hh := hg'.comp (0:ℂ) h
  have he : (fun y : ℝ => kernel c y u) =ᶠ[𝓝 (0:ℝ)]
      (fun y : ℝ => G ((c:ℂ)*(1-(y:ℂ)*u))) := by
    filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with y hy
    rw [kernel_real hc hy hu,← Complex.ofReal_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_mul,G_real]
    refine mul_pos hc (sub_pos.mpr ?_)
    rcases hu.1.eq_or_lt with h'|h'
    · rw [← h',mul_zero]; exact zero_lt_one
    · exact (mul_lt_of_lt_one_left h' hy).trans_le hu.2
  rw [← Complex.ofReal_zero] at hf hh
  have h₁ := hf.comp_ofReal
  have h₂ := hh.comp_ofReal
  rw [Complex.ofReal_zero] at h₁
  exact h₁.deriv.symm.trans (he.deriv_eq.trans (h₂.deriv.trans (by ring)))

end CLRT.Laplace
