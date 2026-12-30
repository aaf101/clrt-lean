module
public import CLRT.KummerReal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The subtracted constant in the real Mellin integral of `sec:logproof`. -/
@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CLRT.Kummer.Mellin
variable {s x : ℝ}

private theorem subtracted {t : ℝ} (h : 0 ≤ t) :
    |exp (-t)-1| ≤ t ∧ |exp (-t)-1| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)))]
  constructor <;> linarith [Real.add_one_le_exp (-t),Real.exp_pos (-t)]

private theorem base_int (hs : s ∈ Ioo (-1:ℝ) 0) :
    IntegrableOn (fun t : ℝ => (exp (-t)-1)*t^(s-1)) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ => (exp (-t)-1)*t^(s-1)) volume := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  have hi : IntegrableOn (fun t : ℝ => t^s) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    exact hs.1
  constructor
  · apply hi.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg ht.1.le _)]
    apply (mul_le_mul_of_nonneg_right (subtracted ht.1.le).1 (rpow_nonneg ht.1.le _)).trans
    rw [rpow_sub_one ht.1.ne',mul_div_cancel₀ _ ht.1.ne']
  · apply (integrableOn_Ioi_rpow_of_lt (by linarith [hs.2] : s-1 < -1)
      zero_lt_one).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := zero_le_one.trans (le_of_lt (show 1<t from ht))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg h _)]
    exact mul_le_of_le_one_left (rpow_nonneg h _) (subtracted h).2


private theorem base_cont (hs : s ∈ Ioo (-1:ℝ) 0) :
    ContinuousWithinAt (fun t : ℝ => (exp (-t)-1)*t^s) (Ici 0) 0 := by
  have hp : 0 < s+1 := by linarith [hs.1]
  have hl := (continuousAt_rpow_const 0 (s+1) (.inr hp.le)).continuousWithinAt (s := Ici 0)
  unfold ContinuousWithinAt at *
  simp only [zero_rpow hp.ne'] at hl
  simp only [neg_zero,exp_zero,sub_self,zero_mul]
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : 0 ≤ t := ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg hn _)]
  apply (mul_le_mul_of_nonneg_right (subtracted hn).1 (rpow_nonneg hn _)).trans
  rcases hn.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_rpow hp.ne']
  rw [rpow_add h,rpow_one,mul_comm]

/-- Integration by parts of the constant term before `lem:angular`. -/
theorem constant (hs : s ∈ Ioo (-1:ℝ) 0) :
    IntegrableOn (fun t : ℝ => (exp (-t)-1)*t^(s-1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (exp (-t)-1)*t^(s-1)) = Gamma s := by
  have hl : Tendsto (fun t : ℝ => (exp (-t)-1)*t^s) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.sub_const 1).mul
      (tendsto_rpow_neg_atTop (neg_pos.mpr hs.2)))
  have hp : 0 < s+1 := by linarith [hs.1]
  have h₁ := (base_int hs).const_mul s
  have h₂ := GammaIntegral_convergent hp
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun t : ℝ => (exp (-t)-1)*t^s)
        (s*((exp (-t)-1)*t^(s-1)) - exp (-t)*t^(s+1-1)) t := by
    have ht' : 0<t := ht
    convert (((hasDerivAt_id' t).neg.exp.sub_const 1).mul
      (hasDerivAt_rpow_const (p := s) (.inl ht'.ne'))) using 1
    simp only [Pi.neg_apply,add_sub_cancel_right]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (base_cont hs) hd (h₁.sub' h₂) hl
  rw [integral_sub h₁ h₂,integral_const_mul,←Gamma_eq_integral hp,Gamma_add_one hs.2.ne,
    neg_zero,exp_zero,sub_self,zero_mul,sub_zero,sub_eq_zero] at h
  exact ⟨base_int hs,mul_left_cancel₀ hs.2.ne h⟩

end CLRT.Kummer.Mellin
