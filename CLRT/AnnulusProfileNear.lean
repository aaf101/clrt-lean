module

public import CLRT.AnnulusProfileInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The flat endpoint estimates for the critical profiles in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

def Near (U : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ x ∈ Ioc (1:ℝ) (3/2),
    |U x| * (x-1)^j ≤ K * exp (-(x-1)⁻¹)

private theorem flat_compare (j : ℕ) {d t : ℝ} (ht : 0 < t) (htd : t ≤ d) (hd : d ≤ 1) :
    exp (-t⁻¹) * d^j ≤ (j.factorial+1) * 2^j * exp (-d⁻¹) * t^j := by
  have hd₀ : 0 < d := ht.trans_le htd
  rcases le_or_gt d (2*t) with hl|hl
  · have hh := exp_le_exp.mpr (neg_le_neg ((inv_le_inv₀ hd₀ ht).mpr htd))
    calc
      _ ≤ exp (-d⁻¹) * (2*t)^j := by gcongr
      _ = 1 * 2^j * exp (-d⁻¹) * t^j := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; simp
  · have hh : exp (-t⁻¹) ≤ exp (-d⁻¹) * exp (-(2*t)⁻¹) := by
      rw [← exp_add,exp_le_exp]
      field_simp
      linarith
    calc
      _ ≤ exp (-d⁻¹) * exp (-(2*t)⁻¹) * 1 := by
        exact mul_le_mul hh (pow_le_one₀ hd₀.le hd) (by positivity) (by positivity)
      _ ≤ exp (-d⁻¹) * (j.factorial * (2*t)^j) := by
        rw [mul_one]
        gcongr
        exact exponential_flat (by positivity) _
      _ = j.factorial * 2^j * exp (-d⁻¹) * t^j := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; simp


theorem profile_abs (hν : 0 < ν) (hx : 0 < x) (h : ∀ y ∈ Icc (0:ℝ) x, |U y| ≤ C) :
    |profile ν U x| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0 (left_mem_Icc.mpr hx.le))
  have hi : |∫ v in (0:ℝ)..x, v^(ν-1)*U v| ≤ x^(ν-1)*C*x := by
    have h₁ : ∀ y ∈ uIoc (0:ℝ) x, ‖y^(ν-1)*U y‖ ≤ x^(ν-1)*C := by
      rw [uIoc_of_le hx.le]
      intro y hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hy.1.le _)]
      exact mul_le_mul (pow_le_pow_left₀ hy.1.le hy.2 _) (h y ⟨hy.1.le,hy.2⟩)
        (abs_nonneg _) (by positivity)
    simpa [Real.norm_eq_abs,abs_of_pos hx] using intervalIntegral.norm_integral_le_of_norm_le_const h₁
  rw [profile,abs_mul,abs_of_pos (by positivity : 0 < (x^ν)⁻¹),inv_mul_le_iff₀ (by positivity)]
  convert hi using 1
  rw [mul_right_comm (x^(ν-1)) C x,← pow_succ,Nat.sub_add_cancel hν]


theorem Near.profile (hν : 0 < ν) (h : Near U) (hl : ∀ t ≤ (1:ℝ), U t = 0) :
    Near (CLRT.Annulus.profile ν U) := by
  obtain ⟨K,hK,j,hh⟩ := h
  refine ⟨K*((j.factorial+1)*2^j),by positivity,j,fun x hx => ?_⟩
  have hx₀ : 0 < x-1 := sub_pos.mpr hx.1
  rw [← le_div_iff₀ (pow_pos hx₀ _)]
  apply profile_abs hν (by linarith only [hx₀])
  intro y hy
  rw [le_div_iff₀ (pow_pos hx₀ _)]
  rcases le_or_gt y 1 with hy₁|hy₁
  · rw [hl y hy₁,abs_zero,zero_mul]
    positivity
  have hy₀ := sub_pos.mpr hy₁
  apply le_of_mul_le_mul_right _ (pow_pos hy₀ j)
  rw [mul_right_comm]
  calc
    _ ≤ K * exp (-(y-1)⁻¹) * (x-1)^j := by
      exact mul_le_mul_of_nonneg_right (hh y ⟨hy₁,hy.2.trans hx.2⟩) (pow_nonneg hx₀.le _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (flat_compare j hy₀ (sub_le_sub_right hy.2 1) (by linarith [hx.2]))
        hK.le).trans_eq (by ring)


theorem bump_exp (hx : 1 < x) : bump x ≤ exp (-(x-1)⁻¹) := by
  rcases lt_or_ge x 2 with hu|hu
  · rw [bump_formula ⟨hx,hu⟩,exp_le_exp,neg_le_neg_iff,inv_le_inv₀ (sub_pos.mpr hx)
      (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hu))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hx.le) (by linarith)
  · rw [bump_zero (fun h => hu.not_gt h.2)]
    exact (exp_pos _).le


theorem RegularBump.near (h : RegularBump U) : Near U := by
  obtain ⟨K,hK,j,hh⟩ := h.value
  refine ⟨2^j*K,by positivity,j,fun x hx => ?_⟩
  have h₁ := sub_pos.mpr hx.1
  have h₂ : 0 < 2-x := by linarith [hx.2]
  calc
    _ ≤ |U x| * (2 * ((x-1)*(2-x)))^j := by
      gcongr
      nlinarith [hx.2]
    _ = 2^j * (|U x| * ((x-1)*(2-x))^j) := by rw [mul_pow]; ring
    _ ≤ 2^j * (K * bump x) :=
      mul_le_mul_of_nonneg_left (hh x ⟨hx.1,by linarith⟩) (by positivity)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_left (bump_exp hx.1) (by positivity)


theorem profile_bump_upper (hν : 0 < ν) (hx : 1 < x) :
    profile ν bump x ≤ exp (-(x-1)⁻¹) := by
  refine (le_abs_self _).trans (profile_abs hν (by linarith) ?_)
  intro y hy
  rw [abs_of_nonneg (bump_nonneg _)]
  rcases le_or_gt y 1 with hl|hl
  · rw [bump_left y hl]; exact (exp_pos _).le
  exact (bump_exp hl).trans (exp_le_exp.mpr (neg_le_neg
    ((inv_le_inv₀ (sub_pos.mpr hx) (sub_pos.mpr hl)).mpr (sub_le_sub_right hy.2 _))))


private theorem bump_short (hx : x ∈ Ioc (1:ℝ) (3/2)) (hy : y ∈ Icc (x-(x-1)^2) x) :
    1 < y ∧ exp (-4) * exp (-(x-1)⁻¹) ≤ bump y := by
  have hd := sub_pos.mpr hx.1
  have hl : (x-1)/2 ≤ y-1 := by nlinarith [hx.2,hy.1]
  have hy₀ : 1 < y := by linarith
  have hy₁ : y < 2 := by linarith [hy.2,hx.2]
  have h₁ : (y-1)⁻¹ ≤ (x-1)⁻¹ + 2 := by
    have hv := sub_pos.mpr hy₀
    field_simp
    nlinarith [hy.1,mul_le_mul_of_nonneg_right hl hd.le]
  have h₂ : (2-y)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hy₁)]
    linarith [hy.2,hx.2]
  refine ⟨hy₀, ?_⟩
  rw [bump,expNegInvGlue,expNegInvGlue,ite_eq_right (sub_pos.mpr hy₀).not_ge,
    ite_eq_right (sub_pos.mpr hy₁).not_ge,← exp_add,← exp_add,exp_le_exp]
  linarith


/-- The leading critical weight controls the flat endpoint in `sec:rapid`. -/
theorem profile_bump_lower (ν : ℕ) (hx : x ∈ Ioc (1:ℝ) (3/2)) :
    exp (-4) / 2^ν * (x-1)^2 * exp (-(x-1)⁻¹) ≤ profile ν bump x := by
  let g := fun y => y^(ν-1)*bump y
  have h₀ : 0 < x := by linarith [hx.1]
  have h₁ : 0 ≤ x-(x-1)^2 := by nlinarith [hx.1,hx.2]
  have h₂ : x-(x-1)^2 ≤ x := sub_le_self _ (sq_nonneg _)
  have hc : Continuous g := (continuous_id.pow _).mul bump_smooth.continuous
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_nonneg (pow_nonneg hy.1.le _) (bump_nonneg _)
  have hh := intervalIntegral.integral_mono_interval h₁ h₂ le_rfl hp (hc.intervalIntegrable _ _)
  have hi : (∫ _ in (x-(x-1)^2)..x, exp (-4) * exp (-(x-1)⁻¹)) ≤
      ∫ y in (0:ℝ)..x, g y := by
    apply le_trans _ hh
    apply intervalIntegral.integral_mono_on h₂ intervalIntegrable_const (hc.intervalIntegrable _ _)
    intro y hy
    obtain ⟨hy₀,hp⟩ := bump_short hx hy
    exact hp.trans (le_mul_of_one_le_left (bump_nonneg _) (one_le_pow₀ hy₀.le))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at hi
  rw [profile,le_inv_mul_iff₀ (by positivity)]
  apply le_trans _ hi
  calc
    _ ≤ 2^ν * (exp (-4) / 2^ν * (x-1)^2 * exp (-(x-1)⁻¹)) := by gcongr; linarith [hx.2]
    _ = _ := by field_simp

end CLRT.Annulus

