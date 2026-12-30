module

public import CLRT.SaddleNode
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}


namespace Node
variable (D : Node b r M)

theorem point_center (θ : ℝ) : ‖D.point θ-D.x‖ = D.ρ := by
  rw [point,add_sub_cancel_left,norm_mul,unit_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg D.radius.le]

theorem point_sub (θ : ℝ) :
    D.point θ - D.base = (D.ρ:ℂ)*(unit θ-1) := by
  rw [point,base,Complex.ofReal_add]
  ring

theorem point_distance (θ : ℝ) : ‖D.point θ-D.base‖ = D.ρ * ‖unit θ-1‖ := by
  rw [point_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg D.radius.le]

theorem point_close (θ : ℝ) : ‖D.point θ-D.base‖ ≤ r/2 := by
  rw [point_distance]
  have hh : ‖unit θ-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [unit_norm,norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left hh D.radius.le,D.small']

theorem point_mem (θ : ℝ) : D.point θ ∈ closedBall (D.x:ℂ) (2*r) := by
  rw [mem_closedBall,dist_eq_norm,point_center]
  linarith only [D.h.radius,D.small']

theorem amplitude_change (θ : ℝ) : ‖D.a (D.point θ)-D.a D.base‖ ≤ M * |θ| := by
  have h := remainder D.h.radius D.h.upper (D.h.amplitude.mono D.sub)
    (fun z hz => D.h.a_bd z (D.sub hz)) (D.point_close θ) 1
  simp only [Finset.sum_range_one,coeff,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,pow_zero,mul_one,pow_one,point_distance] at h
  have hr := D.h.radius
  have hM := D.h.upper
  have hh : (2*M/r)*D.ρ ≤ M := by
    calc
      _ ≤ (2*M/r)*(r/4) := mul_le_mul_of_nonneg_left D.small' (by positivity)
      _ = M/2 := by field_simp;ring
      _ ≤ M := by linarith
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul hh (unit_distance_le θ) (norm_nonneg _) hM.le)

private theorem line (θ : ℝ) :
    (D.P:ℂ)*((D.point θ-D.base)*deriv D.p D.base) =
      (D.j:ℂ)*(unit θ-1) := by
  rw [point_sub,← D.balance_complex]
  ring

theorem linear (θ : ℝ) :
    ‖D.H θ - (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I)‖ ≤
      D.j/2 * (1-Real.cos θ) := by
  have h := remainder D.h.radius D.h.upper (D.h.phase.mono D.sub)
    (fun z hz => D.h.p_bd z (D.sub hz)) (D.point_close θ) 2
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    coeff,iteratedDeriv_zero,iteratedDeriv_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,pow_zero,mul_one,pow_one] at h
  have he : D.H θ - (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I) =
      D.P * (D.p (D.point θ) -
        (D.p D.base + deriv D.p D.base * (D.point θ-D.base))) := by
    rw [H]
    linear_combination D.line θ
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg D.large.le]
  refine (mul_le_mul_of_nonneg_left h D.large.le).trans ?_
  rw [D.point_distance,mul_pow,unit_distance]
  calc
    _ = 4 * ((D.P * D.ρ^2 * (M/r^2)) * (1-Real.cos θ)) := by ring
    _ ≤ 4 * (D.j/8*(1-Real.cos θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D.scale
        (sub_nonneg.mpr (Real.cos_le_one θ))) (by norm_num)
    _ = _ := by ring

theorem gaussian (hθ : |θ| ≤ Real.pi) :
    (D.H θ).re ≤ -1/Real.pi^2 * D.j * θ^2 := by
  have he := (Complex.re_le_norm _).trans (D.linear θ)
  rw [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.sub_re,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,
    Complex.ofReal_im,unit,Complex.exp_ofReal_mul_I_re] at he
  calc
    _ ≤ (D.j:ℝ)/2*(Real.cos θ-1) := by linarith only [he]
    _ ≤ (D.j:ℝ)/2*((1-2/Real.pi^2 * θ^2)-1) := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.cos_le_one_sub_mul_cos_sq hθ) 1) (half_pos D.order).le
    _ = _ := by ring

theorem second_scale : |D.P*D.ρ^2*D.ζ| ≤ D.j/8 := by
  rw [abs_mul,abs_of_pos (mul_pos D.large (sq_pos_of_pos D.radius))]
  exact (mul_le_mul_of_nonneg_left D.zeta_bound
    (mul_pos D.large (sq_pos_of_pos D.radius)).le).trans D.scale

theorem third_scale : D.P * (2*M/r^3) * D.ρ^3 ≤ D.j := by
  have hr := D.h.radius
  have hM := D.h.upper
  have hP := D.large
  calc
    _ = (D.P * D.ρ^2 * (M/r^2)) * (2*D.ρ/r) := by field_simp
    _ ≤ D.j/8 * 1 := mul_le_mul D.scale
      ((div_le_one hr).mpr (by linarith only [D.small',hr]))
      (div_nonneg (mul_nonneg (by norm_num) D.radius.le) hr.le) (by positivity)
    _ ≤ _ := by linarith only [D.order]

private theorem second (θ : ℝ) :
    ‖D.H θ - (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I) -
      (D.P:ℂ)*D.ρ^2*D.ζ*(unit θ-1)^2‖ ≤ D.j * |θ|^3 := by
  have h := remainder D.h.radius D.h.upper (D.h.phase.mono D.sub)
    (fun z hz => D.h.p_bd z (D.sub hz)) (D.point_close θ) 3
  have h₀ : coeff D.p D.base 0 = D.p D.base := by simp [coeff]
  have h₁ : coeff D.p D.base 1 = deriv D.p D.base := by simp [coeff]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    h₀,h₁,← D.second_real,pow_zero,mul_one,pow_one] at h
  have he : D.H θ - (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I) -
      (D.P:ℂ)*D.ρ^2*D.ζ*(unit θ-1)^2 = D.P * (D.p (D.point θ) -
        (D.p D.base + deriv D.p D.base * (D.point θ-D.base) +
          D.ζ * (D.point θ-D.base)^2)) := by
    rw [H,point_sub,← D.balance_complex]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg D.large.le]
  refine (mul_le_mul_of_nonneg_left h D.large.le).trans ?_
  rw [D.point_distance,mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul D.third_scale (pow_le_pow_left₀
    (norm_nonneg _) (unit_distance_le θ) _) (by positivity) D.order.le

theorem cubic (hθ : |θ| ≤ 1) :
    ‖D.H θ + (D.B:ℂ)*(θ:ℂ)^2/2‖ ≤ 3*D.j * |θ|^3 := by
  have h₁ := D.second θ
  have h₂ : ‖(D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I+(θ:ℂ)^2/2)‖ ≤ D.j*|θ|^3 := by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (unit_third hθ) D.order.le
  have h₃ : ‖((D.P*D.ρ^2*D.ζ:ℝ):ℂ)*((unit θ-1)^2+(θ:ℂ)^2)‖ ≤ D.j/8*(2*|θ|^3) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul D.second_scale (unit_square hθ) (norm_nonneg _) (by positivity)
  have he : D.H θ + (D.B:ℂ)*(θ:ℂ)^2/2 =
      (D.H θ - (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I) -
        (D.P:ℂ)*D.ρ^2*D.ζ*(unit θ-1)^2) +
      (D.j:ℂ)*(unit θ-1-(θ:ℂ)*Complex.I+(θ:ℂ)^2/2) +
      ((D.P*D.ρ^2*D.ζ:ℝ):ℂ)*((unit θ-1)^2+(θ:ℂ)^2) := by
    unfold B
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  linarith only [mul_nonneg D.order.le (pow_nonneg (abs_nonneg θ) 3)]

end Node

end CLRT.Saddle

