module
public import CLRT.SlopeReserveWindowRule
import all CLRT.CalDerivativeDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


variable {δ E : ℝ} {p : ℝ × ℝ}


open ProbabilityTheory

/-- In the moving interval of `sec:angular`, the density ratio is bounded
independently of its left endpoint, once that endpoint is at least one. -/
theorem density_ratio (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l ≥ (1:ℝ), ∀ x ∈ band l, ∀ y ∈ band l,
      density n x ≤ D * density n y := by
  let a := ((n:ℝ)+1)/2
  have ha : 0 < a := by unfold a;positivity
  refine ⟨2^a*2*exp 1,by positivity,?_⟩
  intro l hl x hx y hy
  have hp := one_pos.trans_le (hl.trans hx.1)
  have hq := one_pos.trans_le (hl.trans hy.1)
  have hu : x^a ≤ 2^a*y^a := by
    rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hq.le]
    exact rpow_le_rpow hp.le (by linarith [hx.2,hy.1]) ha.le
  have hv : x^(a-1) ≤ 2^a*2*y^(a-1) := by
    rw [rpow_sub_one hp.ne',rpow_sub_one hq.ne',←mul_div_assoc,div_le_div_iff₀ hp hq]
    apply (mul_le_mul_of_nonneg_right hu hq.le).trans
    nlinarith only [mul_le_mul_of_nonneg_left
      (show y ≤ 2*x by linarith [hy.2,hx.1]) (show 0 ≤ 2^a*y^a by positivity)]
  have he : exp (-(1/2*x)) ≤ exp 1*exp (-(1/2*y)) := by
    rw [←exp_add,exp_le_exp]
    linarith [hy.2,hx.1]
  change gammaPDFReal a (1/2) x ≤ _*gammaPDFReal a (1/2) y
  rw [gammaPDFReal,gammaPDFReal,ite_eq_left hp.le,ite_eq_left hq.le]
  have hγ := Real.Gamma_pos_of_pos ha
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) he
    (by positivity) (by positivity)).trans_eq (by ring)

theorem density_covers (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l ≥ (1:ℝ), ∀ y ∈ band l,
      (chiSqLaw (n+1)).real (band l) ≤ D*density n y := by
  obtain ⟨D,hD,he⟩ := density_ratio n
  refine ⟨D,hD,?_⟩
  intro l hl y hy
  have hi : IntegrableOn (density n) (band l) :=
    ContinuousOn.integrableOn_compact (band_compact _) fun x hx =>
      (CalDerivative.density_cont n (one_pos.trans_le (hl.trans hx.1))).continuousWithinAt
  have hh := setIntegral_mono_on (hi.mono_set Ioc_subset_Icc_self)
    (integrableOn_const (C:=D*density n y) measure_Ioc_lt_top.ne)
    measurableSet_Ioc (fun x hx => he _ hl _ (Ioc_subset_Icc_self hx) y hy)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,add_sub_cancel_left,
    max_eq_left zero_le_one,one_mul,←CalDerivative.density_Ioc] at hh
  rw [band,measureReal_def,measure_congr Ioc_ae_eq_Icc.symm]
  exact hh

theorem band_apart (n : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ l ≥ (1:ℝ), ∀ w : ℝ,
      k*(chiSqLaw (n+1)).real (band l) ≤
      ∫ d in band l, (d-w)^2 ∂chiSqLaw (n+1) := by
  obtain ⟨D,hD,hd⟩ := density_covers n
  refine ⟨(1/16)*(1/4)/D,by positivity,?_⟩
  intro l hl w
  have hx : ∃ x : ℝ, Ioc x (x+1/4) ⊆ band l ∧
      ∀ d ∈ Ioc x (x+1/4), (1:ℝ)/16 ≤ (d-w)^2 := by
    by_cases hh : w ≤ l+1/2
    · refine ⟨l+3/4,fun d h => ⟨by linarith [h.1],by linarith [h.2]⟩,?_⟩
      intro d h
      nlinarith only [show (1:ℝ)/4 ≤ d-w by linarith [h.1]]
    refine ⟨l,fun d h => ⟨h.1.le,by linarith [h.2]⟩,?_⟩
    intro d h
    nlinarith only [show (1:ℝ)/4 ≤ w-d by linarith [h.2]]
  obtain ⟨x,hx,he⟩ := hx
  have hi : IntegrableOn (fun d => (d-w)^2) (band l) (chiSqLaw (n+1)) :=
    ContinuousOn.integrableOn_compact (band_compact _) (by fun_prop)
  have h₁ := setIntegral_mono_on
    (integrable_const ((1:ℝ)/16)) (hi.mono_set hx) measurableSet_Ioc he
  rw [setIntegral_const,smul_eq_mul,CalDerivative.density_Ioc] at h₁
  have hi' : IntegrableOn (density n) (band l) :=
    ContinuousOn.integrableOn_compact (band_compact _) fun y hy =>
      (CalDerivative.density_cont n (one_pos.trans_le (hl.trans hy.1))).continuousWithinAt
  have h₂ := setIntegral_mono_on
    (integrableOn_const (C:=(chiSqLaw (n+1)).real (band l)/D)
      measure_Ioc_lt_top.ne)
    (hi'.mono_set hx) measurableSet_Ioc fun d h =>
      (div_le_iff₀ hD).mpr ((hd l hl d (hx h)).trans_eq (mul_comm _ _))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,add_sub_cancel_left,
    max_eq_left (by norm_num : (0:ℝ) ≤ 1/4)] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 1/16)).trans h₁
  exact (le_of_eq (by ring)).trans (h₃.trans (setIntegral_mono_set hi
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => @hx _)))

theorem density_band (hc : 0 < c) (hC : c ≤ C) :
    ∃ k U : ℝ, 0 < k ∧ 0 < U ∧ ∀ y ∈ Icc c C, density 0 y ∈ Icc k U := by
  have hf : ContinuousOn (density 0) (Icc c C) := fun _ h =>
    (SlopeReserve.density_cont (hc.trans_le h.1)).continuousWithinAt
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hC) hf
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hC) hf
  exact ⟨_,_,CalDerivative.density_pos 0 (hc.trans_le hl.1),
    CalDerivative.density_pos 0 (hc.trans_le hr.1),fun _ hy => ⟨hmin hy,hmax hy⟩⟩

def normMass (n : ℕ) (l s A : ℝ) :=
  ∫ d in band l, weight s A d ∂chiSqLaw (n+1)

def varMass (n : ℕ) (l s A w : ℝ) :=
  (∫ d in band l, weight s A d * (d-w)^2 ∂chiSqLaw (n+1))/normMass n l s A

/-- The variance is bounded below on the full moving interval even when its
mass tends to zero. The assertion holds about any center, in particular its
own normalized mean. -/
theorem variance_uniform (n : ℕ) (hc : 0 < c) (hC : c ≤ C) :
    ∃ k : ℝ, 0 < k ∧ ∀ l ≥ (1:ℝ), ∀ s A : ℝ, (∀ d ∈ band l, A-s*d ∈ Icc c C) →
      k * (chiSqLaw (n+1)).real (band l) ≤ normMass n l s A ∧
      ∀ w : ℝ, k ≤ varMass n l s A w := by
  obtain ⟨v,hv,hv'⟩ := band_apart n
  obtain ⟨k,U,hk,hU,hh⟩ := density_band hc hC
  refine ⟨min k (k*v/U),lt_min hk (by positivity),?_⟩
  intro l hl s A h
  have hm := band_pos n hl
  have hc' : ContinuousOn (weight s A) (band l) := fun d hd =>
    ((SlopeReserve.density_cont (hc.trans_le (h d hd).1)).comp (f:=fun d => A-s*d)
      (by fun_prop)).continuousWithinAt
  have hi : IntegrableOn (weight s A) (band l) (chiSqLaw (n+1)) :=
    hc'.integrableOn_compact (band_compact _)
  have h₁ := setIntegral_mono_on (integrable_const k) hi (band_meas _)
    (fun d hd => (hh _ (h d hd)).1)
  have h₂ := setIntegral_mono_on hi (integrable_const U) (band_meas _)
    (fun d hd => (hh _ (h d hd)).2)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h₁ h₂
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le).trans h₁,fun w => ?_⟩
  have hx : ContinuousOn (fun d => (d-w)^2) (band l) := by fun_prop
  have h₃ := setIntegral_mono_on
    ((continuousOn_const (c:=k) |>.mul hx).integrableOn_compact (μ:=chiSqLaw (n+1)) (band_compact _))
    ((hc'.mul hx).integrableOn_compact (band_compact _)) (band_meas _)
    (fun d hd => mul_le_mul_of_nonneg_right (hh _ (h d hd)).1 (sq_nonneg _))
  simp only [Pi.mul_apply] at h₃
  rw [integral_const_mul] at h₃
  apply (min_le_right _ _).trans
  rw [varMass,le_div_iff₀ (show 0 < normMass n l s A from (mul_pos hk hm).trans_le h₁)]
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ k*v/U)).trans
  exact (le_of_eq (by field_simp)).trans
    ((mul_le_mul_of_nonneg_left (hv' l hl w) hk.le).trans h₃)

end CLRT.SlopeWindow

