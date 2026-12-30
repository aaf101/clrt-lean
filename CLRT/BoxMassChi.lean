module

public import CLRT.SectorRadialMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null mass of thin chi-square shells in Appendix C

Integrating against exp(x/2) removes the Gaussian weight. The remaining
ball mass is proportional to the kth power of the radius, so differencing
two balls controls shells even when their width is exponentially small.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.Scale

def ballConstant (n : ℕ) :=
  ∫ x in Icc (0:ℝ) 1, Real.exp (x/2) ∂chiSqLaw (n+1)

private theorem weighted_integrable (n : ℕ) (a b : ℝ) :
    IntegrableOn (fun x => Real.exp (x/2)) (Icc a b) (chiSqLaw (n+1)) :=
  (show Continuous (fun x : ℝ => Real.exp (x/2)) by fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem ballConstant_pos (n : ℕ) : 0 < ballConstant n := by
  have h := setIntegral_mono_on (integrable_const (1:ℝ)) (weighted_integrable n 0 1)
    measurableSet_Icc (fun x hx => Real.one_le_exp_iff.mpr (div_nonneg hx.1 (by norm_num)))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  exact lt_of_lt_of_le (ENNReal.toReal_pos ((chiSqLaw_interval n le_rfl zero_lt_one).trans_le
    (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)) h

private theorem weighted_ball (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Icc (0:ℝ) b, Real.exp (x/2) ∂chiSqLaw (n+1)) =
    Real.sqrt b^(n+1) * ballConstant n := by
  have h := Sector.scale_ball (n+1) (Real.sqrt_pos.mpr hb)
    (f := fun x => Real.exp (x/2)) (by fun_prop)
  rw [Real.sq_sqrt hb.le] at h
  rw [h,ballConstant,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [mul_assoc,← Real.exp_add]
  ring_nf


private theorem weighted_shell (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Real.sqrt b^(n+1) - Real.sqrt a^(n+1)) * ballConstant n ≤
    (chiSqLaw (n+1)).real (Ioc a b) * Real.exp (b/2) := by
  have hi := (weighted_integrable n a b).mono_set Ioc_subset_Icc_self
  have he := setIntegral_union
    (show Disjoint (Icc 0 a) (Ioc a b) from disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
    measurableSet_Ioc (weighted_integrable n 0 a) hi
  rw [Icc_union_Ioc_eq_Icc ha.le hab, weighted_ball n ha, weighted_ball n (ha.trans_le hab)] at he
  have h := setIntegral_mono_on hi (integrable_const (Real.exp (b/2))) measurableSet_Ioc
    (fun x hx => Real.exp_le_exp.mpr (by linarith [hx.2]))
  rw [setIntegral_const,smul_eq_mul] at h
  linarith only [he,h]

private theorem shell_width (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b-a ≤ (Real.sqrt b^(n+1)-Real.sqrt a^(n+1)) * (2*b) := by
  have ha' := Real.one_le_sqrt.mpr ha
  have hb' := Real.one_le_sqrt.mpr (ha.trans hab)
  have hu := Real.sqrt_le_sqrt hab
  have hl : Real.sqrt b-Real.sqrt a ≤ Real.sqrt b^(n+1)-Real.sqrt a^(n+1) := by
    refine le_trans (le_mul_of_one_le_right (sub_nonneg.mpr hu) (one_le_pow₀ ha' (n := n))) ?_
    rw [sub_mul,pow_succ',pow_succ']
    exact sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg a) hu _)
      (Real.sqrt_nonneg b)) le_rfl
  have hb := Real.sq_sqrt (zero_le_one.trans (ha.trans hab))
  have hu' : Real.sqrt b + Real.sqrt a ≤ 2*b := by nlinarith
  refine le_trans ?_ (mul_le_mul hl hu' (by positivity) ((sub_nonneg.mpr hu).trans hl))
  nlinarith [Real.sq_sqrt (zero_le_one.trans ha)]


/-- A lower bound uniform over all shells contained in [1,U]. -/
theorem chi_shell_mass (n : ℕ) {a r U : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (hu : a+r ≤ U) :
    r * (ballConstant n/(2*U)) * Real.exp (-(U/2)) ≤
    (chiSqLaw (n+1)).real (Ioc a (a+r)) := by
  have ha' := zero_lt_one.trans_le ha
  have h := le_add_of_nonneg_right (a := a) hr.le
  have hU := ha'.trans_le (h.trans hu)
  have h₁ := shell_width n ha h
  rw [add_sub_cancel_left] at h₁
  have h₂ := weighted_shell n ha' h
  rw [← mul_div_assoc,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (ballConstant_pos n).le) ?_
  rw [mul_right_comm]
  exact mul_le_mul
    (h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      measureReal_nonneg)) (by linarith) (by positivity) (mul_nonneg measureReal_nonneg
      (Real.exp_pos _).le)

/-- A lower bound for a folded-normal interval, using its positive branch. -/
theorem folded_mass {a r C : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hu : a+r ≤ C) :
    r * gaussianPDFReal 0 1 C ≤
    (gaussianReal 0 1).real (abs ⁻¹' Ioc a (a+r)) := by
  have hs : Ioc a (a+r) ⊆ abs ⁻¹' Ioc a (a+r) := by
    intro x hx
    simpa only [mem_preimage, abs_of_nonneg (ha.trans hx.1.le)] using hx
  apply le_trans _ (measureReal_mono hs)
  have h := setIntegral_mono_on
    (integrableOn_const (μ := volume) (C := gaussianPDFReal 0 1 C)
      (s := Ioc a (a+r)) measure_Ioc_lt_top.ne)
    (integrable_gaussianPDFReal 0 1).restrict measurableSet_Ioc (fun x hx => by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      nlinarith [ha.trans hx.1.le,hx.2.trans hu])
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,add_sub_cancel_left,
    max_eq_left hr.le] at h
  apply h.trans_eq
  rw [← integral_indicator_one measurableSet_Ioc,integral_gaussianReal_eq_integral_smul
    one_ne_zero,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [indicator,Pi.one_apply,smul_eq_mul]
  split <;> simp

end CLRT.Scale

