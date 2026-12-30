module

public import CLRT.PoleCalibrationCDF
public import CLRT.PoleCalibrationMoments
public import CLRT.AxisCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Scale

private def F (x : ℝ) := (chiSqLaw 1).real (Iic x)

private theorem cdf_integrable (n : ℕ) (x X : ℝ) :
    Integrable (fun y => F (x*(1-y/X))) (chiSqLaw (n+1)) := by
  have hc : Continuous F := (chiCalibration n).continuous
  exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]
    exact chi_cdf_abs _)

private def B (c x X d : ℝ) (y : ℝ) :=
  F (x*(1-y/X)) - F c - d*((x-c) - x/X * y)

private theorem mean_error (n : ℕ) {c x X : ℝ} (d : ℝ)
    (he : Calibration.M (chiCalibration n) x X = (chiSqLaw 1).real (Iic c)) :
    (∫ y, B c x X d y ∂chiSqLaw (n+1)) = -d*((x-c) - x/X * ((n:ℝ)+1)) := by
  have hi := (chi_id_integrable (n+1)).const_mul (x/X)
  unfold B
  rw [integral_sub ((cdf_integrable n x X).sub' (integrable_const (F c)))
      (((integrable_const (x-c)).sub' hi).const_mul d),
    integral_sub (cdf_integrable _ _ _) (integrable_const _),integral_const_mul,
    integral_sub (integrable_const _) hi, integral_const_mul,chi_mean,
    integral_const, integral_const, probReal_univ,one_smul,one_smul]
  change Calibration.M (chiCalibration n) x X - F c - _ = _
  rw [he,F,sub_self,zero_sub,neg_mul]


private theorem fluctuation {x c X y : ℝ} (hx : 0 < x) (hl : x ≤ c+1) :
    (x*(1-y/X)-c)^2 ≤ 2*((x-c)^2 + ((c+1)^2*X⁻¹^2)*y^2) := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hl 2)
    (sq_nonneg (X⁻¹*y))
  rw [div_eq_mul_inv]
  nlinarith only [h,sq_nonneg ((x-c)+x*y*X⁻¹)]

private theorem mean_bound (n : ℕ) {c x X d K : ℝ} (hx : 0 < x) (hl : x ≤ c+1)
    (hd : 0 < d) (hK : 0 < K)
    (ht : ∀ u, |F u - F c - d*(u-c)| ≤ K*(u-c)^2)
    (he : Calibration.M (chiCalibration n) x X = (chiSqLaw 1).real (Iic c)) :
    d * |(x-c) - x/X * ((n:ℝ)+1)| ≤
    2*K*((x-c)^2 + ((c+1)^2*X⁻¹^2)*(∫ y, y^2 ∂chiSqLaw (n+1))) := by
  have hi := (chi_power_integrable (n+1) 2).const_mul ((c+1)^2*X⁻¹^2)
  let V (y : ℝ) := 2*K*((x-c)^2 + ((c+1)^2*X⁻¹^2)*y^2)
  have hv : Integrable V (chiSqLaw (n+1)) :=
    ((integrable_const ((x-c)^2)).add hi).const_mul (2*K)
  have h : ∀ᵐ y ∂chiSqLaw (n+1), ‖B c x X d y‖ ≤ V y := by
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,B,show x-c-x/X*y=x*(1-y/X)-c by ring]
    refine (ht _).trans ?_
    unfold V
    rw [mul_comm (2:ℝ) K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (fluctuation hx hl) hK.le
  have hh := norm_integral_le_of_norm_le hv h
  unfold V at hh
  rw [mean_error n d he,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hd,integral_const_mul,
    integral_add (integrable_const _) hi,integral_const_mul,integral_const,
    probReal_univ,one_smul] at hh
  exact hh


/-- Integrating the Taylor formula against the residual law gives a
quadratic error in the change of the cutoff and the inverse second axis. -/
theorem pole_axis_error (n : ℕ) {α c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ X : ℝ in atTop,
      let x := axisCut n α X
      |(x-c) - x/X * ((n:ℝ)+1)| ≤ L*((x-c)^2 + X⁻¹^2) := by
  obtain ⟨d,K,hd,hK,ht⟩ := chi_cdf_taylor hc
  let U := (c+1)^2*(∫ y, y^2 ∂chiSqLaw (n+1))
  let H := max 1 U
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2*K*H/d,by positivity,?_⟩
  filter_upwards [axisCut_eventually n hα,
    (axisCut_limit n hα hc he).eventually (gt_mem_nhds (lt_add_one c))] with X hX hu
  intro x
  have h := mean_bound n hX.1 hu.le hd hK ht (hX.2.1.trans he.symm)
  rw [div_mul_eq_mul_div (2*K*H), le_div_iff₀ hd,mul_comm _ d]
  apply h.trans
  rw [mul_assoc (2*K),mul_add H]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end CLRT.Scale

