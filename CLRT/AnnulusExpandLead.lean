module

public import CLRT.AnnulusExpandAverage
public import CLRT.AnnulusExpandIntegrable
import all CLRT.Mixture
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}

private theorem ax_exp (n : ℕ) (b : ℝ) :
    Integrable (fun z => exp (b*(z 1))) (gaussian (0:Noise n)) ∧
      (∫ z : Noise n, exp (b*z 1) ∂gaussian 0) = exp (b^2/2) := by
  let m : Noise n := Pi.single 1 b
  have he (z : Noise n) : colDot m z = b * z 1 := by
    simp [m,colDot,Pi.single_apply,ite_mul]
  have hm : colSq m = b^2 := by simp [m,colSq,Pi.single_apply,ite_pow]
  have h := column_tilt m (f := fun _ => (1:ℝ)) measurable_const
  simp only [hm,he,integral_const,probReal_univ,one_smul,one_mul,neg_div,exp_neg] at h
  exact ⟨by simpa only [he] using integrable_exp_dot m,
    by rw [inv_mul_eq_div] at h; exact (div_eq_one_iff_eq (exp_pos _).ne').mp h.symm⟩

theorem ax_cosh (n : ℕ) (b : ℝ) :
    (∫ z : Noise n, cosh (b*z 1) ∂gaussian 0) = exp (b^2/2) := by
  obtain ⟨hi,he⟩ := ax_exp n b
  obtain ⟨hi',he'⟩ := ax_exp n (-b)
  simp_rw [cosh_eq,← neg_mul]
  rw [integral_div,integral_add hi hi',he,he',neg_sq]
  ring

theorem mix_even_h (n : ℕ) (a r t h c : ℝ) (f : ℝ → ℝ) :
    mix n a f (r,t,-h,c) = mix n a f (r,t,h,c) := by
  simp [mix,kernel,base,boundary,trial,CLRT.Annulus.Expansion.h,x,u,radius,shifted,neg_div]

theorem mix_even_u (n : ℕ) (a r t H c : ℝ) (hf : Supported f) :
    mix n a f (r,-t,H,c) = mix n a f (r,t,H,c) := by
  have he : (gaussian (0:Noise n)).map Neg.neg = gaussian (0:Noise n) := by
    simpa using neg_gaussian (0:Noise n)
  unfold mix
  conv_lhs => rw [← he,integral_map measurable_neg.aemeasurable
    (kernel_measurable _ hf _).aestronglyMeasurable]
  simp [kernel,base,boundary,trial,h,x,u,radius,shifted,neg_div]

theorem mix_zero (n : ℕ) (a H z : ℝ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hz : 0 ≤ z) (hH : H^2 ≤ 1) :
    mix n a f (r,0,H,z^2) = Scalar.ratio (a*√(1-H^2)) z * f r := by
  have hR : radius (r,0,H,z^2) (0:Noise n) = r := by
    simp [radius,shifted,x,colSq,Pi.single_apply,ite_pow,sqrt_sq hr.le]
  have hB : √(boundary (r,0,H,z^2)) = z*√(1-H^2) := by
    simp [boundary,x,u,h,trial,hr.ne',sqrt_mul (sq_nonneg z),sqrt_sq hz]
  unfold mix kernel base
  simp only [u,zero_smul,hR,hB,x,h,Pi.zero_apply,add_zero]
  simp_rw [mul_div_cancel_right₀ _ hr.ne',show ∀ z : Noise n, a*H*r*z 1/r = a*H*z 1 from
    fun _ => by field_simp]
  rw [integral_const_mul,ax_cosh,Scalar.ratio]
  rw [show -(a*√(1-H^2))^2/2 = -(a^2)/2 + (a*H)^2/2 by
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr hH)];ring,exp_add]
  rw [show a*(z*√(1-H^2)) = a*√(1-H^2)*z by ring]
  ring

end Expansion

end CLRT.Annulus

