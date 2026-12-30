module

public import CLRT.SaddleTaylor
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


/-- Local data on a common complex disk. After shrinking, the phase
derivative and amplitude have a common positive lower bound on its
real diameter. -/
structure Window (b r M x : ℝ) (p a : ℂ → ℂ) : Prop where
  lower : 0 < b
  radius : 0 < r
  upper : 0 < M
  phase : AnalyticOnNhd ℂ p (closedBall (x:ℂ) (2*r))
  amplitude : AnalyticOnNhd ℂ a (closedBall (x:ℂ) (2*r))
  p_bd : ∀ z ∈ closedBall (x:ℂ) (2*r), ‖p z‖ ≤ M
  a_bd : ∀ z ∈ closedBall (x:ℂ) (2*r), ‖a z‖ ≤ M
  real : ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) (2*r) →
    (p t).im = 0 ∧ (a t).im = 0 ∧ b ≤ (a t).re ∧ b ≤ (deriv p t).re

def limitRadius (b r M : ℝ) := min (r/4) (b*r^2/(8*M))

structure Node (b r M : ℝ) where
  x : ℝ
  p : ℂ → ℂ
  a : ℂ → ℂ
  h : Window b r M x p a
  j : ℕ
  P : ℝ
  ρ : ℝ
  order : 0 < (j : ℝ)
  large : 0 < P
  radius : 0 < ρ
  small : ρ ≤ limitRadius b r M
  balance : P * ρ * (deriv p (x+ρ:ℝ)).re = (j:ℝ)

theorem limitRadius_pos (hb : 0 < b) (hr : 0 < r) (hM : 0 < M) :
    0 < limitRadius b r M := by unfold limitRadius; positivity

theorem Window.mem (h : Window b r M x p a) (hρ : ρ ∈ Icc 0 (limitRadius b r M)) :
    ((x+ρ:ℝ):ℂ) ∈ ball (x:ℂ) (2*r) := by
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg hρ.1]
  linarith only [h.radius,hρ.2.trans (min_le_left _ _)]

theorem Window.exists_radius (h : Window b r M x p a) (hj : 0 < (j:ℝ))
    (hP : 0 < P) (hK : (j:ℝ) ≤ P * (limitRadius b r M * b)) :
    ∃ ρ ∈ Ioc 0 (limitRadius b r M), P*ρ*(deriv p (x+ρ:ℝ)).re = (j:ℝ) := by
  let f (y : ℝ) := P * y * (deriv p (x+y:ℝ)).re
  have h₀ : f 0 = 0 := by simp [f]
  have hr := limitRadius_pos h.lower h.radius h.upper
  have hc : ContinuousOn f (Icc (0:ℝ) (limitRadius b r M)) := by
    have h₁ : ContinuousOn (fun y : ℝ => deriv p (x+y:ℝ)) (Icc 0 (limitRadius b r M)) :=
      h.phase.deriv.continuousOn.comp (by fun_prop)
        (fun _ hy => ball_subset_closedBall (h.mem hy))
    exact (continuousOn_const.mul (continuousOn_id' _)).mul h₁.re
  have he : (j:ℝ) ≤ f (limitRadius b r M) := by
    have hs := (h.real _ (ball_subset_closedBall (h.mem (right_mem_Icc.mpr hr.le)))).2.2.2
    apply hK.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (mul_pos hP hr).le
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hr.le hc
    (show (j:ℝ) ∈ Icc _ _ from ⟨h₀.trans_le hj.le,he⟩)
  exact ⟨y,⟨hy.1.lt_of_ne (fun hh => hj.ne ((congrArg f hh).symm.trans h₀ |>.symm.trans hy')),hy.2⟩,hy'⟩

namespace Node
variable (D : Node b r M)

def base := D.x+D.ρ
def point (θ : ℝ) := (D.x:ℂ)+(D.ρ:ℂ)*unit θ
def ζ := (coeff D.p (D.base:ℂ) 2).re
def B := (D.j:ℝ)+2*D.P*D.ρ^2*D.ζ
def H (θ : ℝ) := (D.P:ℂ)*(D.p (D.point θ)-D.p D.base) - (D.j:ℂ)*(θ:ℂ)*Complex.I

theorem small' : D.ρ ≤ r/4 := D.small.trans (min_le_left _ _)

theorem inner : (D.base:ℂ) ∈ ball (D.x:ℂ) (2*r) :=
  D.h.mem ⟨D.radius.le,D.small⟩

theorem sub : closedBall (D.base:ℂ) r ⊆ closedBall (D.x:ℂ) (2*r) := by
  apply closedBall_subset_closedBall'
  rw [base,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    add_sub_cancel_left,abs_of_pos D.radius]
  linarith only [D.h.radius,D.small']

theorem p_real (j : ℕ) : (coeff D.p D.base j).im = 0 := by
  apply coeff_real (D.h.phase _ (ball_subset_closedBall D.inner))
  filter_upwards [(Complex.continuous_ofReal.tendsto D.base).eventually
    (isOpen_ball.mem_nhds D.inner)] with y hy
  exact (D.h.real _ (ball_subset_closedBall hy)).1

theorem first_real : ((deriv D.p D.base).re : ℂ) = deriv D.p D.base := by
  refine Complex.ext rfl ?_
  simpa [coeff,iteratedDeriv_one] using (D.p_real 1).symm

theorem second_real : (D.ζ : ℂ) = coeff D.p D.base 2 :=
  Complex.ext rfl (D.p_real 2).symm

theorem balance_complex :
    (D.P:ℂ)*D.ρ*deriv D.p D.base = D.j := by
  rw [← D.first_real,← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact (congrArg Complex.ofReal D.balance).trans (Complex.ofReal_natCast _)

theorem lower_radius : D.P * D.ρ * b ≤ D.j := by
  rw [← D.balance]
  exact mul_le_mul_of_nonneg_left
    (D.h.real _ (ball_subset_closedBall D.inner)).2.2.2 (mul_pos D.large D.radius).le

theorem upper_radius : (D.j:ℝ) ≤ D.P * D.ρ * (M/r) := by
  have hh := coeff_bound D.h.radius (D.h.phase.mono D.sub)
    (fun z hz => D.h.p_bd z (D.sub hz)) 1
  simp only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,pow_one] at hh
  rw [← D.balance]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hh)
    (mul_pos D.large D.radius).le

theorem scale : D.P * D.ρ^2 * (M/r^2) ≤ D.j/8 := by
  have hr := D.h.radius
  have hM := D.h.upper
  have hs : D.ρ ≤ b*r^2/(8*M) := D.small.trans (min_le_right _ _)
  have hx : D.ρ*(M/r^2) ≤ b/8 := by
    field_simp at hs ⊢
    linarith only [hs]
  have hy := mul_le_mul_of_nonneg_left hx (mul_pos D.large D.radius).le
  linarith only [hy,D.lower_radius]

theorem zeta_bound : |D.ζ| ≤ M/r^2 :=
  (Complex.abs_re_le_norm _).trans (coeff_bound D.h.radius (D.h.phase.mono D.sub)
    (fun z hz => D.h.p_bd z (D.sub hz)) 2)

theorem curvature : D.j/2 ≤ D.B ∧ D.B ≤ 2*D.j := by
  have hh : |D.P*D.ρ^2*D.ζ| ≤ D.j/8 := by
    rw [abs_mul,abs_of_pos (mul_pos D.large (sq_pos_of_pos D.radius))]
    exact (mul_le_mul_of_nonneg_left D.zeta_bound
      (mul_pos D.large (sq_pos_of_pos D.radius)).le).trans D.scale
  unfold B
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,D.order]

theorem B_pos : 0 < D.B := (half_pos D.order).trans_le D.curvature.1

end Node

end CLRT.Saddle

