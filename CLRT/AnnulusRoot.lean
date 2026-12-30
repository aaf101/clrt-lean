module
public import CLRT.AnnulusMoment
import all CLRT.AnnulusMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Appendix F.1 of `sec:rapid`. Remove both endpoint singularities before
applying the intermediate value theorem to p(2−p) times the limiting moment. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


private theorem remainder (z : ℝ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ a, coeff z 0 a = (z^2-1)/2*a^2 + a^3*f a := by
  obtain ⟨g,hg,_,h,hc⟩ := factor_two z
  refine ⟨dslope g 0,continuous_iff_continuousAt.2 fun a => ((hg a).dslope 0).continuousAt,?_⟩
  intro a
  have hs := sub_smul_dslope g 0 a
  rw [sub_zero,smul_eq_mul,hc] at hs
  rw [h]
  linear_combination -a^2 * hs

private theorem near_residual {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p : ℝ => ∫ a in Ioc (0:ℝ) 1, f a * a^(2-p)) (Icc (0:ℝ) 2) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply continuousOn_of_dominated (bound := fun _ => B)
  · intro p _; fun_prop
  · intro p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg ha.1.le _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one ha.1.le ha.2
      (sub_nonneg.mpr hp.2))).trans (hB a ⟨ha.1.le,ha.2⟩)
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha' : 0 < a := ha.1
    fun_prop

private theorem ratio_int (z : ℝ) : Integrable (fun a => Scalar.ratio a z) := by
  have h (b : ℝ) : Integrable (fun a : ℝ => exp (-(1/2:ℝ)*a^2) * exp (a*b)) := by
    have h₁ := ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).comp_sub_right b).mul_const
      (exp (b^2/2))
    apply h₁.congr
    filter_upwards with x
    rw [←exp_add,←exp_add]
    congr 1; ring
  apply (((h z).add (h (-z))).div_const 2).congr
  filter_upwards with a
  simp only [Scalar.ratio,cosh_eq,Pi.add_apply,mul_neg]
  rw [show -(1/2:ℝ)*a^2 = -a^2/2 by ring]
  ring

private theorem ratio_bound (z : ℝ) {a p : ℝ} (ha : a ∈ Ioi (1:ℝ)) (hp : 0 ≤ p) :
    ‖Scalar.ratio a z * weight p a‖ ≤ Scalar.ratio a z := by
  have ha' : 0 < a := zero_lt_one.trans ha
  have h : 0 ≤ Scalar.ratio a z := (mul_pos (exp_pos _) (cosh_pos _)).le
  rw [weight,norm_mul,Real.norm_of_nonneg h,Real.norm_of_nonneg (rpow_nonneg ha'.le _)]
  exact mul_le_of_le_one_right h (Real.rpow_le_one_of_one_le_of_nonpos
    (show 1 < a from ha).le (by linarith))

private theorem far_residual (z : ℝ) :
    ContinuousOn (fun p : ℝ => ∫ a in Ioi (1:ℝ), Scalar.ratio a z * weight p a)
      (Icc (0:ℝ) 2) := by
  apply continuousOn_of_dominated (bound := fun a => Scalar.ratio a z)
  · intro p _; unfold Scalar.ratio weight; fun_prop
  · intro p hp
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ha => ratio_bound z ha hp.1
  · exact (ratio_int z).integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : 0 < a := zero_lt_one.trans ha
    unfold weight; fun_prop

private theorem near_split {z p : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ a, coeff z 0 a = (z^2-1)/2*a^2 + a^3*f a) (hp : p < 2) :
    (∫ a in Ioc (0:ℝ) 1, coeff z 0 a * weight p a) =
      (z^2-1)/2 * (1/(2-p)) + ∫ a in Ioc (0:ℝ) 1, f a * a^(2-p) := by
  have h₁ := (rpow_near (p := 1-p) (by linarith)).const_mul ((z^2-1)/2)
  have h₂ : IntegrableOn (fun a => f a * a^(2-p)) (Ioc (0:ℝ) 1) :=
    ((hf.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp.le))).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have h₃ : (∫ a in Ioc (0:ℝ) 1, a^(1-p)) = 1/(2-p) := by
    rw [←intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by linarith)),
      Real.one_rpow,Real.zero_rpow (by linarith),sub_zero,show 1-p+1 = 2-p by ring]
  rw [←h₃,←integral_const_mul,←integral_add h₁ h₂]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a ha
  have h (m : ℕ) : a^m * weight p a = a^((m:ℝ)+(-1-p)) := by
    rw [weight, Real.rpow_add ha.1,Real.rpow_natCast]
  dsimp only
  rw [he,add_mul,mul_assoc _ (a^2),h,mul_comm (a^3),mul_assoc _ (a^3),h]
  push_cast
  ring_nf

private theorem far_split (z : ℝ) {p : ℝ} (hp : 0 < p) :
    (∫ a in Ioi (1:ℝ), coeff z 0 a * weight p a) =
      (∫ a in Ioi (1:ℝ), Scalar.ratio a z * weight p a) - 1/p := by
  have hi : IntegrableOn (fun a => Scalar.ratio a z * weight p a) (Ioi (1:ℝ)) :=
    (ratio_int z).integrableOn.mono' (by unfold Scalar.ratio weight; fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ha => ratio_bound z ha hp.le)
  have h₁ : -1-p < -1 := by linarith
  have h₂ : (∫ a in Ioi (1:ℝ), weight p a) = 1/p := by
    unfold weight
    rw [integral_Ioi_rpow_of_lt h₁ zero_lt_one,Real.one_rpow,show -1-p+1 = -p by ring]
    ring
  have ht : IntegrableOn (weight p) (Ioi 1) := integrableOn_Ioi_rpow_of_lt h₁ zero_lt_one
  rw [← h₂,← integral_sub hi ht]
  simp only [coeff,sub_mul,one_mul]

/-- Appendix F.1 of `sec:rapid`. The integrable remainder is continuous up to both
endpoints, so the poles of I_p and their signs are explicit. -/
theorem moment_expansion (z : ℝ) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc 0 2) ∧ ∀ p ∈ Ioo (0:ℝ) 2,
      moment z p 0 = (z^2-1)/2 * (1/(2-p)) + R p - 1/p := by
  obtain ⟨f,hf,he⟩ := remainder z
  refine ⟨_,(near_residual hf).add (far_residual z),fun p hp => ?_⟩
  have hi := moment_integrable (order_two z) hp.1 (by exact_mod_cast hp.2) 0
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union] at hi
  rw [moment,← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.1 hi.2,
    near_split hf he hp.2,far_split z hp.1]
  simp only [Pi.add_apply]
  ring

/-- The root used to weight the shifts when the limiting cutoff exceeds one. -/
theorem moment_root {z : ℝ} (hz : 1 < z) : ∃ p ∈ Ioo (0:ℝ) 2, moment z p 0 = 0 := by
  obtain ⟨R,hR,he⟩ := moment_expansion z
  let F := fun p => (z^2-1)/2*p + R p * p * (2-p) - (2-p)
  have hc : ContinuousOn F (Icc 0 2) := by unfold F; fun_prop
  have ha : F 0 < 0 := by simp [F]
  have hb : 0 < F 2 := by unfold F; nlinarith
  obtain ⟨p,hp,h⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) hc
    (show 0 ∈ Ioo (F 0) (F 2) from ⟨ha,hb⟩)
  refine ⟨p,hp,?_⟩
  have hx := hp.1
  have hy := sub_pos.mpr hp.2
  apply mul_left_cancel₀ (mul_pos hx hy).ne'
  rw [mul_zero,he p hp,← h]
  unfold F
  field_simp

end CLRT.Annulus
