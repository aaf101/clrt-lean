module

public import CLRT.SaddleGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}


namespace Node
variable (D : Node b r M)
open Real (sqrt)

def integrand (θ : ℝ) := Complex.exp (D.H θ) * (D.a (D.point θ) / D.a D.base)
def rescaled (t : ℝ) :=
  (Icc (-Real.pi * sqrt D.B) (Real.pi * sqrt D.B)).indicator
    (fun t => D.integrand (t / sqrt D.B)) t

theorem amp_lower : b ≤ ‖D.a D.base‖ :=
  (D.h.real _ (ball_subset_closedBall D.inner)).2.2.1.trans (Complex.re_le_norm _)

theorem amp_ne : D.a D.base ≠ 0 :=
  norm_pos_iff.mp (D.h.lower.trans_le D.amp_lower)

theorem point_cont : Continuous D.point := by unfold point unit; fun_prop

theorem integrand_cont : Continuous D.integrand := by
  have ha : Continuous (fun θ => D.a (D.point θ)) := D.h.amplitude.continuousOn.comp_continuous
    D.point_cont D.point_mem
  have hp : Continuous (fun θ => D.p (D.point θ)) := D.h.phase.continuousOn.comp_continuous
    D.point_cont D.point_mem
  unfold integrand H
  fun_prop

theorem rescaled_meas : Measurable D.rescaled :=
  (D.integrand_cont.measurable.comp (measurable_id.div_const _)).indicator measurableSet_Icc

theorem mem_window {t : ℝ} :
    t ∈ Icc (-Real.pi*sqrt D.B) (Real.pi*sqrt D.B) ↔ |t / sqrt D.B| ≤ Real.pi := by
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr D.B_pos),
    abs_le,neg_mul]
  rfl

theorem rescaled_norm (t : ℝ) :
    ‖D.rescaled t‖ ≤ Real.exp (-(1/(2*Real.pi^2)) * t^2) * (M/b) := by
  have hb := D.h.lower
  have hM := D.h.upper
  unfold rescaled
  by_cases ht : t ∈ Icc (-Real.pi*sqrt D.B) (Real.pi*sqrt D.B)
  · rw [indicator_of_mem ht,integrand,norm_mul,Complex.norm_exp,norm_div]
    refine mul_le_mul (Real.exp_le_exp.mpr ((D.gaussian (D.mem_window.mp ht)).trans ?_))
      (div_le_div₀ hM.le (D.h.a_bd _ (D.point_mem _)) hb D.amp_lower)
      (by positivity) (by positivity)
    rw [div_pow,Real.sq_sqrt D.B_pos.le]
    have hB := D.B_pos
    have hπ := Real.pi_pos
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right D.curvature.2 (sq_nonneg t)]
  · rw [indicator_of_notMem ht,norm_zero]
    positivity

theorem cubic_scaled (t : ℝ) (ht : |t / sqrt D.B| ≤ 1) :
    ‖D.H (t / sqrt D.B) + (t:ℂ)^2/2‖ ≤ (6*|t|^3)/sqrt D.B := by
  have hB := D.B_pos
  have hu := Real.sq_sqrt hB.le
  have hs := Real.sqrt_pos.mpr hB
  have he : D.B * (t / sqrt D.B)^2 = t^2 := by rw [div_pow,hu]; field_simp
  have hh := D.cubic ht
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,he,Complex.ofReal_pow] at hh
  refine hh.trans ?_
  rw [abs_div,abs_of_pos hs,div_pow]
  field_simp
  rw [hu]
  linarith only [mul_le_mul_of_nonneg_right D.curvature.1 (pow_nonneg (abs_nonneg t) 3)]

theorem rescale :
    (∫ t, D.rescaled t) =
      (sqrt D.B:ℂ) * ∫ θ in -Real.pi..Real.pi, D.integrand θ := by
  have hB := Real.sqrt_pos.mpr D.B_pos
  have hp := Real.pi_pos
  have hh : -Real.pi*sqrt D.B ≤ Real.pi*sqrt D.B :=
    mul_le_mul_of_nonneg_right (neg_le_self hp.le) hB.le
  unfold rescaled
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_div D.integrand hB.ne',mul_div_cancel_right₀ _ hB.ne',
    mul_div_cancel_right₀ _ hB.ne',Complex.real_smul]

end Node

open Real (sqrt)
def largeOrder (b r M : ℝ) := Filter.comap (Node.j (b := b) (r := r) (M := M)) atTop

theorem sqrt_limit (b r M : ℝ) :
    Tendsto (fun D => sqrt D.B) (largeOrder b r M) atTop := by
  have ht : Tendsto (fun D : Node b r M => (D.j:ℝ)) (largeOrder b r M) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_comap
  exact Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun D => D.curvature.1) (ht.atTop_div_const (by norm_num : (0:ℝ)<2)))

theorem exponent_limit (b r M t : ℝ) :
    Tendsto (fun D => D.H (t/sqrt D.B)) (largeOrder b r M) (𝓝 (-(t:ℂ)^2/2)) := by
  have ht := (sqrt_limit b r M).const_div_atTop t
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ ((sqrt_limit b r M).const_div_atTop (6*|t|^3))
  filter_upwards [ht.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with D hD
  rw [neg_div,sub_neg_eq_add]
  exact D.cubic_scaled t hD.le

theorem amplitude_limit (b r M t : ℝ) :
    Tendsto (fun D => D.a (D.point (t/sqrt D.B)) / D.a D.base) (largeOrder b r M)
      (𝓝 (1:ℂ)) := by
  have ht := (sqrt_limit b r M).const_div_atTop t
  have hh := (ht.abs.const_mul M).div_const b
  rw [abs_zero,mul_zero,zero_div] at hh
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm (fun D => ?_) hh
  rw [div_sub_one D.amp_ne,norm_div]
  exact div_le_div₀ (mul_nonneg D.h.upper.le (abs_nonneg _))
    (D.amplitude_change _) D.h.lower D.amp_lower

theorem rescaled_limit (b r M t : ℝ) :
    Tendsto (fun D => D.rescaled t) (largeOrder b r M) (𝓝 (↑(Real.exp (-(1/2)*t^2)):ℂ)) := by
  have hh := (exponent_limit b r M t).cexp.mul (amplitude_limit b r M t)
  rw [mul_one,show -(t:ℂ)^2/2 = ((-(1/2)*t^2:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_exp] at hh
  apply hh.congr'
  have ht := (sqrt_limit b r M).const_div_atTop t
  filter_upwards [ht.abs.eventually
    (gt_mem_nhds (by rw [abs_zero];exact Real.pi_pos : |(0:ℝ)| < Real.pi))] with D hD
  rw [Node.rescaled,indicator_of_mem (D.mem_window.mpr hD.le)]
  rfl

/-- Uniform saddle estimate by dominated convergence, permitting
different centers, amplitudes, phases and scales at each order. -/
theorem integral_limit (b r M : ℝ) :
    Tendsto (fun D => ∫ t, D.rescaled t) (largeOrder b r M)
      (𝓝 (↑(sqrt (2*Real.pi)):ℂ)) := by
  have hπ := Real.pi_pos
  have hs : (∫ t : ℝ, (↑(Real.exp (-(1/2)*t^2)):ℂ)) = (sqrt (2*Real.pi):ℂ) := by
    rw [integral_complex_ofReal,integral_gaussian,show Real.pi / (1/2) = 2*Real.pi by ring]
  rw [← hs]
  unfold largeOrder
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun D => D.rescaled_meas.aestronglyMeasurable)
    (Eventually.of_forall fun D => ae_of_all _ D.rescaled_norm)
    ((integrable_exp_neg_mul_sq (by positivity)).mul_const _) (ae_of_all _ (rescaled_limit b r M))


end CLRT.Saddle

