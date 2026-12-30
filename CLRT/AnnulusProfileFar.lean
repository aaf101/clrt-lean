module

public import CLRT.AnnulusProfileNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tail estimates and clipping for critical profiles in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

def Far (ν : ℕ) (U : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x ≥ (3/2:ℝ), |U x| * x^ν ≤ K

theorem RegularBump.far (h : RegularBump U) (ν : ℕ) : Far ν U := by
  have hc : Continuous (fun t => U t*t^ν) := h.smooth.continuous.mul (continuous_id.pow ν)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 K,by positivity,fun t ht => ?_⟩
  rcases le_or_gt t 2 with hl|hl
  · have h₁ : 1 ≤ t := by linarith
    have hp := hK t ⟨h₁,hl⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ t) ν)] at hp
    exact hp.trans (le_max_right _ _)
  · rw [h.outside (fun h => hl.not_ge h.2.le),abs_zero,zero_mul]
    exact le_trans zero_le_one (le_max_left _ _)


theorem inverse_square_bound {K : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn U (Icc a b)) (h : ∀ y ∈ Icc a b, |U y| ≤ K / y^2) :
    |∫ y in a..b, U y| ≤ K/a := by
  have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun y => -K/y) (K/y^2) y := by
    rw [uIcc_of_le hab]
    intro y hy
    have hp := ha.trans_le hy.1
    convert (hasDerivAt_const y (-K)).div (hasDerivAt_id' y) hp.ne' using 1
    simp
  have hi : IntervalIntegrable (fun y => K/y^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun y hy => (pow_pos (ha.trans_le hy.1) 2).ne')
  have hu := hc.abs
  rw [← uIcc_of_le hab] at hu
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hu.intervalIntegrable hi h).trans ?_)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,neg_div,neg_div]
  linarith [div_nonneg hK (ha.trans_le hab).le]


theorem Far.profile (hc : Continuous U) (h : Far (ν+2) U) :
    Far ν (CLRT.Annulus.profile ν U) := by
  obtain ⟨K,hK,hh⟩ := h
  let g := fun y => y^(ν-1)*U y
  have hg : Continuous g := (continuous_id.pow _).mul hc
  refine ⟨|∫ y in (0:ℝ)..(3/2), g y| + K/(3/2),by positivity,fun x hx => ?_⟩
  have h₀ : 0 < x := by linarith
  have he : |∫ y in (3/2:ℝ)..x, g y| ≤ K/(3/2) := by
    refine inverse_square_bound hK.le (by positivity) hx hg.continuousOn ?_
    intro y hy
    have hy₀ : 0 < y := by linarith [hy.1]
    rw [show g y = _ from rfl,abs_mul,abs_of_pos (pow_pos hy₀ (ν-1)),le_div_iff₀ (by positivity)]
    rw [mul_comm (y^(ν-1)),mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hy.1] : 1 ≤ y)
      (by omega : ν-1+2 ≤ ν+2)) (abs_nonneg _)).trans (hh y hy.1)
  rw [CLRT.Annulus.profile,abs_mul,abs_of_pos (by positivity : 0 < (x^ν)⁻¹),
    mul_comm _ (x^ν),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 (3/2)) (hg.intervalIntegrable _ x)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl he)


theorem profile_bump_far (ν : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ≥ (3/2:ℝ), c ≤ profile ν bump x * x^ν := by
  refine ⟨_,bump_integral_pos ν (show 1 < (3/2:ℝ) by norm_num),fun x hx => ?_⟩
  have h₀ : 0 < x := by linarith
  have hc : Continuous (fun t => t^(ν-1)*bump t) :=
    (continuous_id.pow _).mul bump_smooth.continuous
  rw [profile,mul_comm _ (x^ν),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hx _ (hc.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact mul_nonneg (pow_nonneg hy.1.le _) (bump_nonneg _)


private theorem far_cost {c K p d u : ℝ} (hc : 0 < c) (hK : 0 < K) (hd : 1 ≤ d)
    (hl : c ≤ p*d) (hu : |u| * d ≤ K) (m : ℕ) :
    |u|^(m+1) ≤ (K * (K/c)^m) * p^m := by
  have h₁ : |u| ≤ (K/c)*p := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hd)
    rw [mul_assoc]
    exact hu.trans (by rw [div_mul_eq_mul_div,le_div_iff₀ hc];gcongr)
  rw [pow_succ',mul_assoc,mul_comm ((K/c)^m),← mul_pow]
  apply mul_le_mul ((le_mul_of_one_le_right (abs_nonneg _) hd).trans hu)
    (pow_le_pow_left₀ (abs_nonneg _) _ m) (by positivity) hK.le
  exact h₁.trans_eq (mul_comm _ _)


/-- Lower bounds on the leading critical weight absorb every correction near the
flat endpoint and on the unbounded tail in `sec:rapid`. -/
theorem profile_relative (hν : 0 < ν) (hl : ∀ t ≤ (1:ℝ), U t = 0)
    (hn : Near U) (hf : Far ν U) : Relative (profile ν bump) U := by
  obtain ⟨A,hA,j,ha⟩ := hn
  obtain ⟨K,hK,hk⟩ := hf
  obtain ⟨c,hc,hc'⟩ := profile_bump_far ν
  let E := exp (-4) / 2^ν
  have hE : 0 < E := by unfold E; positivity
  intro m
  let D := (A/E)^(m+1) * ((j+2)*(m+1)).factorial
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max D (K*(K/c)^m),by positivity,fun x => ?_⟩
  have hp := profile_bump_nonneg ν x
  rcases le_or_gt x 1 with h₀|h₀
  · rw [hl x h₀,abs_zero,zero_pow (by omega : m+1 ≠ 0)]
    positivity
  rcases le_or_gt x (3/2) with h₁|h₁
  · have hx : x ∈ Ioc (1:ℝ) (3/2) := ⟨h₀,h₁⟩
    have hu : |U x| * (x-1)^(j+2) ≤ A/E * profile ν bump x := by
      rw [pow_add,← mul_assoc]
      calc
        _ ≤ A * exp (-(x-1)⁻¹) * (x-1)^2 :=
          mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)
        _ = A/E * (E*(x-1)^2 * exp (-(x-1)⁻¹)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (profile_bump_lower ν hx) (by positivity)
    exact (pole_relative (sub_pos.mpr h₀) hp (div_pos hA hE) hu (profile_bump_upper hν h₀) m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (far_cost hc hK (one_le_pow₀ h₀.le) (hc' x h₁.le) (hk x h₁.le) m).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CLRT.Annulus

