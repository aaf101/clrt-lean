module

public import CLRT.FisherStrip
public import CLRT.SwitchLaw
public import CLRT.ChiExp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}

variable {z w : ℝ}
private theorem sq_cdf (x : ℝ) : (chiSqLaw 1).real (Iic x) = miss (√x) 0 := by
  have hm (t : ℝ) (ht : 0 ≤ t) : (chiSqLaw 1).real (Iic t) = miss (√t) 0 := by
    rw [miss_eq_prob, chiSqLaw_one,measureReal_def,Measure.map_apply (by fun_prop)
      measurableSet_Iic]
    have he : (fun x : ℝ => x^2) ⁻¹' Iic t = Icc (-(√t)) (√t) := by
      ext x
      change x^2 ≤ t ↔ -√t ≤ x ∧ x ≤ √t
      rw [← abs_le,le_sqrt (abs_nonneg _) ht,sq_abs]
    rw [he]
    rfl
  rcases le_total 0 x with hx|hx
  · exact hm x hx
  · have h := hm 0 le_rfl
    rw [chiSqLaw_cdf_zero le_rfl,sqrt_zero] at h
    rwa [chiSqLaw_cdf_zero hx,sqrt_eq_zero_of_nonpos hx]

theorem zstar_below (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    zStar hα ≤ √(knownCritical n α q) := by
  have h : zStar hα ^ 2 ≤ knownCritical n α q :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right q 0)
      (sq_pos_of_pos (zStar_spec hα).1) (zStar_cdf hα)).1.le
  rwa [le_sqrt (zStar_spec hα).1.le (critical_positive n hα q).le]

theorem chi_strip (hz : 0 < z) (hc : z ≤ √c) (hw : 0 ≤ w) :
    (chiSqLaw 1).real (Icc (c-w) c) ≤ 2/z * w := by
  have hh : c-w ≤ c := sub_le_self _ hw
  have h : Ioc (c-w) c = Iic c \ Iic (c-w) := by
    ext x
    simp [and_comm]
  rw [← measureReal_congr Ioc_ae_eq_Icc,h,measureReal_sdiff (Iic_subset_Iic.mpr hh)
    measurableSet_Iic,sq_cdf,sq_cdf]
  have h' := miss_lipschitz (sqrt_nonneg c) (sqrt_nonneg (c-w)) 0 0
  rw [sub_self,abs_zero,add_zero,abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hh))] at h'
  refine ((le_abs_self _).trans h').trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hz]
  have hc₀ : 0 < c := sqrt_pos.mp (hz.trans_le hc)
  have he : (√c - √(c-w))*(√c + √(c-w)) ≤ w := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt hc₀.le,sq_sqrt']
    linarith [le_max_left (c-w) 0]
  have hl := mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right (sqrt_nonneg (c-w))))
    (sub_nonneg.mpr (sqrt_le_sqrt hh))
  linarith only [he,hl]

private theorem width_nonneg (a b : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    0 ≤ width a b C t d := by unfold width cap; positivity

private theorem strip_measurable (a b C t c : ℝ) : Measurable (strip a b C t c) := by
  unfold strip width cap
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  simp only [mem_Icc,Set.ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

private theorem width_trivial (a b C t c d : ℝ) :
    (∫ y, strip a b C t c (y,d) ∂chiSqLaw 1) =
      (chiSqLaw 1).real (Icc (c-width a b C t d) c) * (a^2*width a b C t d) := by
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [strip,indicator])

/-- The scale in the width after averaging over the residual. -/
def front (a b C t : ℝ) := (64*t+4*C)/b^2 * exp (a^2/8+16*C)

private theorem width_estimate (a b : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    width a b C t d ≤ 16 * front a b C t * exp (d/8) := by
  have h : d ≤ 16 * exp (d/16) := by linarith [add_one_le_exp (d/16)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (d/32)).le
  rw [mul_assoc 16,← exp_add] at h'
  have hb := h'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show d/16+d/32 ≤ d/8 by linarith)) (by norm_num))
  unfold width cap
  rw [exp_add]
  have h₁ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ front a b C t by unfold front; positivity)
  unfold front at *
  linarith only [h₁]

private theorem strip_integrable (n : ℕ) (a b c : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Integrable (strip a b C t c) ((chiSqLaw 1).prod (chiSqLaw n)) := by
  have hi := ((chi_exp_integrable n).const_mul (a^2*(16*front a b C t))).comp_snd (chiSqLaw 1)
  refine hi.mono' (strip_measurable _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (chiSqLaw_nonneg n)] with p hp
  rw [norm_of_nonneg (strip_nonneg a b c hC ht p.1 hp)]
  have h₁ : 0 ≤ front a b C t := by unfold front; positivity
  have hh := (width_estimate a b hC ht hp).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show p.2/8 ≤ p.2/4 by linarith)) (by positivity))
  unfold strip
  rw [mul_assoc (a^2)]
  split
  · exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  · positivity

private theorem strip_slice (a b : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hz : 0 < z) (hc : z ≤ √c) :
    (∫ y, strip a b C t c (y,d) ∂chiSqLaw 1) ≤
    (2/z * a^2 * (16*front a b C t)^2) * exp (d/4) := by
  rw [width_trivial]
  have hw := width_nonneg a b hC ht hd
  refine (mul_le_mul_of_nonneg_right (chi_strip hz hc hw) (by positivity)).trans ?_
  have hh := pow_le_pow_left₀ hw (width_estimate a b hC ht hd) 2
  rw [mul_pow, sq (exp _),← exp_add,show d/8+d/8 = d/4 by ring] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/z*a^2 by positivity)]

theorem projected_strip_bound (n : ℕ) (a b : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hz : 0 < z) (hc : z ≤ √c) (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    let g := fun S => strip a b C t c ((colDot v S)^2,perp v S)
    Integrable g (Conditional.gaussian 0) ∧
      (∫ S, g S ∂Conditional.gaussian 0) ≤
        (2/z * a^2 * (16*front a b C t)^2) * (∫ d, exp (d/4) ∂chiSqLaw n) := by
  intro g
  let p := fun S => ((colDot v S)^2,perp v S)
  have hm : Measurable p := by unfold p perp colSq colDot; fun_prop
  have hi := strip_integrable n a b c hC ht
  constructor
  · rw [← Switch.joint_squares v hv] at hi
    exact hi.comp_measurable hm
  · unfold g
    rw [← integral_map_of_stronglyMeasurable hm
        (strip_measurable _ _ _ _ _).stronglyMeasurable,
      show (Conditional.gaussian 0).map p = _ from Switch.joint_squares v hv,
      integral_prod_symm _ hi,← integral_const_mul]
    exact integral_mono_ae hi.integral_prod_right ((chi_exp_integrable n).const_mul _)
      ((chiSqLaw_nonneg n).mono fun _ hd => strip_slice a b hC ht hd hz hc)

end CLRT.Fisher

