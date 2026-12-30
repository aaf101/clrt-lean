module
public import CLRT.ChartRate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Geodesic logarithmic cutoff on the two-sphere in `sec:fisher`. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace CLRT.Chart.Geodesic
variable {B r : ℝ}

def profile (B r : ℝ) := if r ≤ 2 then 1 else if r ≤ B then log (B/r)/log (B/2) else 0

def area (B r : ℝ) := 2*π*B*sin (r/B)

theorem area_bounds (hb : 0 < B) (hr : r ∈ Icc (0:ℝ) B) :
    area B r ∈ Icc (0:ℝ) (2*π*r) := by
  have hp := div_nonneg hr.1 hb.le
  have hl := sin_nonneg_of_nonneg_of_le_pi hp
    (((div_le_one hb).mpr hr.2).trans (by linarith [Real.pi_gt_d2]))
  unfold area
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left (sin_le hp) (by positivity : 0 ≤ 2*π*B)).trans_eq ?_
  field_simp

theorem deriv_profile (hr : r ∈ Ioo (2:ℝ) B) :
    HasDerivAt (profile B) (-(r*log (B/2))⁻¹) r := by
  have hp : 0 < r := by linarith [hr.1]
  have hb := hp.trans hr.2
  have hh := ((hasDerivAt_const r (log B)).sub (Real.hasDerivAt_log hp.ne')).div_const (log (B/2))
  rw [zero_sub,neg_div,div_eq_mul_inv (r⁻¹),← mul_inv] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  rw [profile,ite_eq_right (not_le.mpr hs.1),ite_eq_left hs.2.le,
    log_div hb.ne' (by linarith [hs.1] : s ≠ 0)]
  rfl

private theorem log_sq (h : 1 ≤ r) : (log r)^2 ≤ 4*r := by
  have hr := zero_lt_one.trans_le h
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hr)
  rw [log_sqrt hr.le] at hh
  refine (pow_le_pow_left₀ (log_nonneg h) (by linarith : log r ≤ 2*√r) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt hr.le]; ring

private theorem point (hb : 2 < B) (hr : r ∈ Ioc (0:ℝ) B) :
    area B r * profile B r ^ 2 ∈ Icc (0:ℝ) (8*π*B/log (B/2)^2) := by
  have hp := hr.1.trans_le hr.2
  have hL := Real.log_pos (by linarith : (1:ℝ) < B/2)
  obtain ⟨hl,hu⟩ := area_bounds hp (Ioc_subset_Icc_self hr)
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_⟩
  by_cases he : r ≤ 2
  · rw [profile,ite_eq_left he,one_pow,mul_one,le_div_iff₀ (by positivity)]
    have hi := (log_sq (show (1:ℝ) ≤ B/2 by linarith)).trans (by linarith : 4*(B/2) ≤ 2*B)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*π))
      hi (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [profile,ite_eq_right he,ite_eq_left hr.2,div_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := hr.1
  have ht := log_sq ((one_le_div h).mpr hr.2)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*π*r)).trans_eq ?_
  field_simp
  ring

/-- Squared norm of the logarithmic cutoff, including the disk on which it equals one. -/
theorem squared_norm (hb : 2 < B) :
    IntegrableOn (fun r => area B r * profile B r ^ 2) (Ioc 0 B) ∧
    (∫ r in (0:ℝ)..B, area B r * profile B r ^ 2) ≤ 8*π*B^2/log (B/2)^2 := by
  have hm : Measurable (profile B) := by
    unfold profile
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  have h := integrableOn_const (μ:=volume) (s:=Ioc (0:ℝ) B) (C:=8*π*B/log (B/2)^2)
  have ha : Measurable (fun r => area B r * profile B r ^ 2) := by unfold area; fun_prop
  have he := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=B))
  have hi := h.mono_nonneg ha.aestronglyMeasurable (he.mono fun _ hr => (point hb hr).1)
    (he.mono fun _ hr => (point hb hr).2)
  have hp : 0 < B := by linarith
  rw [intervalIntegral.integral_of_le hp.le]
  refine ⟨hi,(integral_mono_ae hi h (he.mono fun _ hr => (point hb hr).2)).trans_eq ?_⟩
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hp.le,smul_eq_mul]; ring

/-- Only the annulus 2 < r < B has a nonconstant profile. This bounds
its entire radial energy in `sec:fisher` by 2π/log(B/2). -/
theorem energy (hb : 2 < B) :
    IntegrableOn (fun r => area B r * (r*log (B/2))⁻¹ ^ 2) (Ioc 2 B) ∧
    (∫ r in (2:ℝ)..B, area B r * (r*log (B/2))⁻¹ ^ 2) ≤ 2*π/log (B/2) := by
  have hp : 0 < B := by linarith
  have hL := Real.log_pos (by linarith : (1:ℝ) < B/2)
  have h0 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 2 B :=
    (continuousOn_id.inv₀ (by
      intro x hx
      rw [uIcc_of_le hb.le] at hx
      exact ne_of_gt (by change 0 < x; linarith [hx.1]))).intervalIntegrable
  have h := h0.1.const_mul (2*π/log (B/2)^2)
  have ha : Measurable (fun r => area B r * (r*log (B/2))⁻¹ ^ 2) := by unfold area; fun_prop
  have he := ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(2:ℝ)) (b:=B))
  have hv (x : ℝ) (hx : x ∈ Ioc 2 B) :
      area B x * (x*log (B/2))⁻¹ ^ 2 ∈ Icc (0:ℝ) (2*π/log (B/2)^2 * x⁻¹) := by
    have hx' : 0 < x := by linarith [hx.1]
    obtain ⟨hl,hu⟩ := area_bounds hp (show x ∈ Icc 0 B from ⟨hx'.le,hx.2⟩)
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq (by field_simp)⟩
  have hi := h.mono_nonneg ha.aestronglyMeasurable (he.mono fun _ hr => (hv _ hr).1)
    (he.mono fun _ hr => (hv _ hr).2)
  rw [intervalIntegral.integral_of_le hb.le]
  refine ⟨hi,(integral_mono_ae hi h (he.mono fun _ hr => (hv _ hr).2)).trans_eq ?_⟩
  rw [integral_const_mul,← intervalIntegral.integral_of_le hb.le,
    integral_inv_of_pos (by norm_num) hp]
  field_simp
end CLRT.Chart.Geodesic
