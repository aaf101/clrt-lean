module

public import CLRT.LaplaceCalibration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

namespace CLRT.Annulus

open Laplace
variable {F : ℂ → ℂ} {q : ℝ}

private theorem exp_small (J : ℕ) :
    ∀ᶠ q : ℝ in atTop, exp (-(q/2)*(1/2)) ≤ (1/q)^J := by
  have ht : Tendsto (fun q : ℝ => q/4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hv : Tendsto (fun q : ℝ => 4^J * ((q/4)^J * exp (-(q/4)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero J).comp ht).const_mul ((4:ℝ)^J)
  filter_upwards [eventually_gt_atTop (0:ℝ),hv.eventually (gt_mem_nhds zero_lt_one)] with q hq h
  rw [show -(q/2)*(1/2) = -(q/4) by ring,div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  change 4^J * ((q/4)^J * exp (-(q/4))) < 1 at h
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at h
  exact h.le

private theorem LT_small (hF : AnalyticOnNhd ℂ F (ball 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ‖LT (q/2) (1/2) F‖ ≤ C*(1/q) := by
  have hsub : MapsTo Complex.ofReal (Icc (0:ℝ) (1/2)) (ball 0 1) := by
    intro r hr
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact hr.2.trans_lt (by norm_num)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn.comp Complex.continuous_ofReal.continuousOn hsub)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨2*(C+1),by positivity,?_⟩
  intro q hq
  have he : ‖LT (q/2) (1/2) F‖ ≤ ∫ r in (0:ℝ)..1/2, C*exp (-(q/2)*r) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    · filter_upwards with r hr
      rw [norm_mul,Complex.norm_exp,← Complex.ofReal_neg,← Complex.ofReal_mul,
        Complex.ofReal_re,mul_comm]
      exact mul_le_mul_of_nonneg_right (hC r ⟨hr.1.le,hr.2⟩) (exp_pos _).le
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  apply he.trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (f := exp) (by linarith : -(q/2) ≠ 0),integral_exp]
  simp only [mul_zero,exp_zero,smul_eq_mul]
  field_simp
  nlinarith only [mul_nonneg h0 (exp_pos (-(q/2^2))).le]

private def LTcoeff (F : ℂ → ℂ) (j : ℕ) := 2^(j+1)*iteratedDeriv j F 0

private theorem LT_series (hF : AnalyticOnNhd ℂ F (ball 0 1)) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      ‖LT (q/2) (1/2) F - ∑ j ∈ Finset.range J, LTcoeff F j * (↑(1/q:ℝ):ℂ)^(j+1)‖ ≤
        C*(1/q)^(J+1) := by
  induction J generalizing F with
  | zero =>
    obtain ⟨C,hC,h⟩ := LT_small hF
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    simpa using h q hq
  | succ J ih =>
    obtain ⟨C,hC,h⟩ := ih hF.deriv
    refine ⟨2*(C+‖F (1/2)‖),by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),h,exp_small (J+1)] with q hq hh he
    let t : ℂ := 1/(q:ℂ)
    have ht : (↑(1/q:ℝ):ℂ) = t := by simp [t]
    let g := ∑ j ∈ Finset.range J, LTcoeff (deriv F) j*t^(j+1)
    have hs : ∑ j ∈ Finset.range (J+1), LTcoeff F j*t^(j+1) =
        2*t*(F 0+g) := by
      rw [Finset.sum_range_succ',add_comm,mul_add]
      unfold g
      rw [Finset.mul_sum]
      refine congrArg₂ (·+·) (by simp [LTcoeff]; ring) ?_
      apply Finset.sum_congr rfl
      intro i _
      simp only [LTcoeff,iteratedDeriv_succ']
      ring
    have hi := LT_parts_step (D := 1/2) (by constructor <;> norm_num) hF (q/2)
    have hr : LT (q/2) (1/2) F - 2*t*(F 0+g) =
        2*t*(LT (q/2) (1/2) (deriv F)-g - Complex.exp (-↑(q/2:ℝ)*↑(1/2:ℝ))*F (1/2:ℝ)) := by
      rw [sub_eq_add_neg _ (Complex.exp _ * _),← hi]
      have hq' : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
      unfold t
      push_cast
      field_simp
      ring
    rw [ht,hs,hr,norm_mul,← ht,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [ht] at hh
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add hh (le_refl _))) (by positivity)).trans ?_
    rw [norm_mul,Complex.norm_exp,← Complex.ofReal_neg,← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.ofReal_div (1:ℝ) (2:ℝ),Complex.ofReal_one,Complex.ofReal_ofNat]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      he (norm_nonneg _))) (by positivity)).trans_eq ?_
    ring

/-- The same coefficients approximate the actual calibration cutoff to
each prescribed order, with the error uniform in sufficiently large q. -/
theorem cutoff_series (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℕ → ℝ, c 0 = zStar hα^2 ∧ c 1 = ((n:ℝ)+1)*zStar hα^2 ∧
    ∀ J : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      |knownCritical n α q - ∑ j ∈ Finset.range (J+1), c j * (1/q)^j| ≤
        C * (1/q)^(J+1) := by
  obtain ⟨ha,h₀,_,he⟩ := lemma_cal n hα
  obtain ⟨M,hM,hh⟩ := he (1/2) (by constructor <;> norm_num)
  let c : ℕ → ℝ := fun j => Nat.casesOn j (zStar hα^2) (fun i => (LTcoeff (C₀ n hα) i).re)
  refine ⟨c,rfl,?_,?_⟩
  · change (LTcoeff (C₀ n hα) 0).re = _
    rw [LTcoeff,iteratedDeriv_zero,h₀]
    norm_num
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  intro J
  obtain ⟨C,hC,h⟩ := LT_series ha J
  refine ⟨M+C,by positivity,?_⟩
  filter_upwards [h,hh,exp_small (J+1)] with q hq ht he'
  have hu := (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    (add_le_add (ht.trans (mul_le_mul_of_nonneg_left he' hM.le)) hq))
  rw [← add_mul] at hu
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.re_sum,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at hu
  rw [Finset.sum_range_succ',add_comm]
  change |knownCritical n α q - (zStar hα ^ 2 * (1/q)^0 +
    ∑ i ∈ Finset.range J, (LTcoeff (C₀ n hα) i).re * (1/q)^(i+1))| ≤ _
  convert hu using 2
  ring

end CLRT.Annulus

