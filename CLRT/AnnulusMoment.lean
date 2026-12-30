module
public import CLRT.AnnulusLarge
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Mellin moments and the dilation recursion in Appendix F.1 of `sec:rapid`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


def weight (p a : ℝ) := a ^ (-1-p)

def moment (z p : ℝ) (j : ℕ) := ∫ a in Ioi (0:ℝ), coeff z j a * weight p a

def OrderAtZero (z : ℝ) (m : ℕ) :=
  ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ ∀ a, coeff z 0 a = a^m*g a

theorem order_two (z : ℝ) : OrderAtZero z 2 := by
  obtain ⟨g,hg,_,h,_⟩ := factor_two z
  exact ⟨g,hg,h⟩

variable {z p : ℝ} {m : ℕ}

private theorem rpow_near (h : -1 < p) :
    IntegrableOn (fun x : ℝ => x^p) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact h

theorem moment_integrable (h : OrderAtZero z m) (hp : 0 < p) (hl : p < m) (j : ℕ) :
    IntegrableOn (fun a => coeff z j a * weight p a) (Ioi 0) := by
  have hc : Continuous (coeff z j) := continuous_iff_continuousAt.mpr fun a =>
    (analytic z j a).continuousAt
  have hm : AEStronglyMeasurable (fun a => coeff z j a * weight p a) volume := by
    unfold weight; fun_prop
  have hb := (coeff_limit z j).norm.eventually (gt_mem_nhds
    (show ‖(if j = 0 then -1 else (0:ℝ))‖ < 2 by split <;> norm_num))
  obtain ⟨A,hA⟩ := eventually_atTop.1 hb
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 1) (b := A)).exists_bound_of_continuousOn
    hc.continuousOn
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · obtain ⟨g,hg,he⟩ := factor h j
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
      (f := g) (fun a _ => (hg a).continuousAt.continuousWithinAt)
    apply ((rpow_near (p := m + (-1-p)) (by linarith)).const_mul B).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha' : 0 < a := ha.1
    rw [he,weight,norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg ha'.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ha'.le _),Real.rpow_add ha',Real.rpow_natCast,
      mul_comm (a^m),mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB a ⟨ha'.le,ha.2⟩) (by positivity)
  · apply ((integrableOn_Ioi_rpow_of_lt (a := -1-p) (by linarith) zero_lt_one).const_mul
      (max C 2)).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : 0 < a := zero_lt_one.trans ha
    rw [weight,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg ha'.le _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases le_total a A with hh|hh
    · exact (hC a ⟨(show 1 < a from ha).le,hh⟩).trans (le_max_left ..)
    · exact (hA a hh).le.trans (le_max_right ..)

private theorem jacobian (z p : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => coeff z j x * x^(-p))
      ((2*j-p) * (coeff z j a * weight p a) -
        2*((j:ℝ)+1) * (coeff z (j+1) a * weight p a)) a := by
  have hd := (analytic z j a).differentiableAt.hasDerivAt
  have he : a^(-p) = a * weight p a := by
    unfold weight
    exact (show a^(-p) = a^(1:ℝ) * a^(-1-p) by
      rw [←Real.rpow_add ha]; ring_nf).trans (by rw [Real.rpow_one])
  convert hd.mul (Real.hasDerivAt_rpow_const (p := -p) (.inl ha.ne')) using 1
  rw [he,show -p-1 = -1-p by ring,coeff]
  dsimp only [weight]
  field_simp
  ring

private theorem low (h : OrderAtZero z m) (hl : p < m) (j : ℕ) :
    ContinuousWithinAt (fun a : ℝ => coeff z j a * a^(-p)) (Ici 0) 0 ∧
    coeff z j 0 * (0:ℝ)^(-p) = 0 := by
  obtain ⟨g,hg,he⟩ := factor h j
  have e (a : ℝ) (ha : a ∈ Ici (0:ℝ)) :
      coeff z j a * a^(-p) = g a * a^((m:ℝ)-p) := by
    rw [he,mul_comm,mul_comm (a^m),mul_left_comm,sub_eq_add_neg]
    by_cases h0 : a = 0
    · subst a
      rw [Real.zero_rpow (by linarith : (m:ℝ) + -p ≠ 0)]
      by_cases hp : -p = 0
      · rw [hp,Real.rpow_zero,one_mul,zero_pow (by exact_mod_cast
            (show (m:ℝ) ≠ 0 by linarith)),mul_zero]
      · rw [Real.zero_rpow hp,zero_mul,mul_zero]
    · rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm h0)),Real.rpow_natCast,mul_comm (a^m)]
  have hc := ((hg 0).continuousAt.mul
    (Real.continuousAt_rpow_const 0 ((m:ℝ)-p) (.inr (by linarith)))).continuousWithinAt (s := Ici 0)
  exact ⟨hc.congr e (e 0 le_rfl), by rw [e 0 le_rfl,Real.zero_rpow (by linarith),mul_zero]⟩

/-- Appendix F.1, `sec:rapid`. Integration by parts of the dilation derivative,
with the endpoint at zero controlled to the relevant order m. -/
theorem recursive_moment (h : OrderAtZero z m) (hp : 0 < p) (hl : p < m) (j : ℕ) :
    (2*j-p) * moment z p j = 2*((j:ℝ)+1) * moment z p (j+1) := by
  obtain ⟨hc,he⟩ := low h hl j
  have ht : Tendsto (fun a => coeff z j a * a ^ (-p)) atTop (𝓝 0) := by
    simpa using (coeff_limit z j).mul (tendsto_rpow_neg_atTop hp)
  have h₁ := (moment_integrable h hp hl j).const_mul (2*(j:ℝ)-p)
  have h₂ := (moment_integrable h hp hl (j+1)).const_mul (2*((j:ℝ)+1))
  have ha := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun _ hx => jacobian z p j hx)
    (h₁.sub h₂) ht
  rw [he,sub_zero,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,sub_eq_zero] at ha
  exact ha

/-- The change of scale in Appendix F.1 of `sec:rapid`. -/
theorem dilation (z p : ℝ) {w : ℝ} (hw : w < 1) :
    (∫ a in Ioi (0:ℝ), (Scalar.ratio (a*√(1-w)) z - 1) * weight p a) =
      (1-w)^(p/2) * moment z p 0 := by
  have hu := sub_pos.mpr hw
  let b := √(1-w)
  have hb : 0 < b := Real.sqrt_pos.mpr hu
  have he : (1-w)^(p/2) = b^p := by
    unfold b
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hu.le]; congr 1; ring
  have h := integral_comp_mul_right_Ioi (fun a => coeff z 0 a * weight p a) 0 hb
  rw [zero_mul,smul_eq_mul] at h
  rw [he,show moment z p 0 = b * (∫ a in Ioi (0:ℝ), coeff z 0 (a*b) * weight p (a*b)) by
    rw [h,mul_inv_cancel_left₀ hb.ne']; rfl,←mul_assoc,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha' : 0 < a := ha
  rw [weight,weight,Real.mul_rpow ha'.le hb.le,coeff]
  have h' : b^p*b*b^(-1-p) = 1 := by
    conv => lhs; lhs; rhs; rw [←Real.rpow_one b]
    rw [← Real.rpow_add hb,← Real.rpow_add hb,show p+1+(-1-p) = 0 by ring,Real.rpow_zero]
  dsimp only
  change (Scalar.ratio (a*b) z - 1) * a^(-1-p) = _
  linear_combination -(Scalar.ratio (a*b) z - 1)*a^(-1-p)*h'

end CLRT.Annulus
