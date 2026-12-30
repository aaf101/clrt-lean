module

public import CLRT.SaddleCauchy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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


/-- Frozen-amplitude linearized phase used for fixed-order coefficients. -/
def linearized (p a : ℂ → ℂ) (P x : ℝ) (z : ℂ) :=
  a x * Complex.exp (P * deriv p x * (z-x))

def centered (p a : ℂ → ℂ) (P x : ℝ) (z : ℂ) :=
  (Complex.exp (P*p x))⁻¹ * kernel p a P z

def threshold (r M : ℝ) := max (1/r) (2*M/(2*r)^2)
def errorCost (r M : ℝ) := Real.exp (M/r) * (M * (2 * (2*M/(2*r)^2)) + M/r)

theorem linearized_coeff (p a : ℂ → ℂ) (P x : ℝ) (j : ℕ) :
    coeff (linearized p a P x) x j =
      a x * (P * deriv p x)^j / (j.factorial:ℂ) := by
  unfold coeff linearized
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const j (fun z => Complex.exp (P * deriv p x * z)) (x:ℂ),
    iteratedDeriv_cexp_const_mul]
  simp

theorem centered_coeff (p a : ℂ → ℂ) (P x : ℝ) (j : ℕ) :
    coeff (centered p a P x) x j =
      coeff (kernel p a P) x j / Complex.exp (P*p x) := by
  unfold coeff centered
  rw [iteratedDeriv_const_mul_field]
  ring

namespace Window
variable (h : Window b r M x p a)
include h

theorem power_pos (hP : threshold r M ≤ P) : 0 < P :=
  (one_div_pos.mpr h.radius).trans_le ((le_max_left _ _).trans hP)

theorem small_disk (hP : threshold r M ≤ P) (hz : z ∈ closedBall (x:ℂ) (1/P)) :
    ‖z-x‖ ≤ (2*r)/2 := by
  have hp := h.power_pos hP
  have hr := h.radius
  have hh : 1/r ≤ P := (le_max_left _ _).trans hP
  rw [div_le_iff₀ hr] at hh
  rw [mem_closedBall,dist_eq_norm] at hz
  exact hz.trans ((div_le_iff₀ hp).mpr (by linarith))

theorem approx_amplitude (hP : threshold r M ≤ P) (hz : z ∈ closedBall (x:ℂ) (1/P)) :
    ‖a z-a x‖ ≤ (M/r)/P := by
  have hr := h.radius
  have hM := h.upper
  have hh := remainder (by positivity) hM h.amplitude h.a_bd (h.small_disk hP hz) 1
  simp only [Finset.sum_range_one,coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,pow_zero,mul_one,pow_one] at hh
  rw [mem_closedBall,dist_eq_norm] at hz
  refine hh.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)
  ring

theorem approx_phase (hP : threshold r M ≤ P) (hz : z ∈ closedBall (x:ℂ) (1/P)) :
    ‖P * p z - P * p x - P * deriv p x * (z-x)‖ ≤ (2*M/(2*r)^2)/P := by
  have hr := h.radius
  have hp := h.power_pos hP
  have hM := h.upper
  have hh := remainder (by positivity) hM h.phase h.p_bd (h.small_disk hP hz) 2
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    coeff,iteratedDeriv_zero,iteratedDeriv_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,pow_zero,mul_one,pow_one] at hh
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [show (P:ℂ)*p z-P*p x-P*deriv p x*(z-x) =
    P*(p z-(p x+deriv p x*(z-x))) by ring,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans ?_
  calc
    _ ≤ P * (2*M/(2*r)^2 * (1/P)^2) := by gcongr
    _ = _ := by field_simp

theorem approx_exp (hP : threshold r M ≤ P) (hz : z ∈ closedBall (x:ℂ) (1/P)) :
    ‖Complex.exp (P*deriv p x*(z-x))‖ ≤ Real.exp (M/r) := by
  have hr := h.radius
  have hp := h.power_pos hP
  have hM := h.upper
  have hh := coeff_bound (by positivity) h.phase h.p_bd 1
  simp only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,pow_one] at hh
  rw [Complex.norm_exp,Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  rw [mem_closedBall,dist_eq_norm] at hz
  calc
    _ ≤ P * (M/(2*r)) * (1/P) := by gcongr
    _ = (M/r)/2 := by field_simp
    _ ≤ _ := half_le_self (by positivity)

theorem approximation (hP : threshold r M ≤ P) (hz : z ∈ closedBall (x:ℂ) (1/P)) :
    ‖centered p a P x z - linearized p a P x z‖ ≤ errorCost r M / P := by
  let q := (P:ℂ)*deriv p x*(z-x)
  let e := (P:ℂ)*p z - P*p x - q
  have hp := h.power_pos hP
  have hr := h.radius
  have hM := h.upper
  have he : ‖e‖ ≤ (2*M/(2*r)^2)/P := h.approx_phase hP hz
  have h₁ := Complex.norm_exp_sub_one_le (he.trans
    ((div_le_one hp).mpr ((le_max_right _ _).trans hP)))
  have h₂ := h.a_bd z (mem_closedBall.mpr (by
    rw [dist_eq_norm]
    linarith only [hr,h.small_disk hP hz]))
  have h₃ : ‖a z*(Complex.exp e-1)+(a z-a x)‖ ≤
      M * (2 * ((2*M/(2*r)^2)/P)) + (M/r)/P := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (h.approx_amplitude hP hz))
    rw [norm_mul]
    exact mul_le_mul h₂ (h₁.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      (norm_nonneg _) hM.le
  have hh : centered p a P x z - linearized p a P x z =
      Complex.exp q * (a z * (Complex.exp e-1)+(a z-a x)) := by
    change (Complex.exp (P*p x))⁻¹ * (a z * Complex.exp (P*p z)) -
      a x * Complex.exp q = _
    have hs : Complex.exp (P*p z)/Complex.exp (P*p x) =
        Complex.exp q * Complex.exp e := by
      rw [← Complex.exp_sub,← Complex.exp_add,show q+e = P*p z-P*p x by unfold e;ring]
    rw [show (Complex.exp (P*p x))⁻¹ * (a z * Complex.exp (P*p z)) =
      a z * (Complex.exp (P*p z)/Complex.exp (P*p x)) by ring,hs]
    ring
  rw [hh,norm_mul]
  refine (mul_le_mul (h.approx_exp hP hz) h₃ (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  unfold errorCost
  ring

/-- The leading term after removal of exp(P p(x)) at each positive
order j has a uniform error bounded by a constant times P^(j−1). -/
theorem fixed_order (hP : threshold r M ≤ P) (j : ℕ) :
    ‖coeff (kernel p a P) x j / Complex.exp (P*p x) -
      a x * (P*deriv p x)^j / (j.factorial:ℂ)‖ ≤ errorCost r M * P^j / P := by
  have hr := h.radius
  have hp := h.power_pos hP
  have hc : AnalyticOnNhd ℂ (centered p a P x) (closedBall (x:ℂ) (1/P)) := by
    intro z hz
    have hz' : z ∈ closedBall (x:ℂ) (2*r) := by
      rw [mem_closedBall,dist_eq_norm]
      linarith only [hr,h.small_disk hP hz]
    exact analyticAt_const.mul
      ((h.amplitude z hz').mul (analyticAt_const.mul (h.phase z hz')).cexp)
  have hl : AnalyticOnNhd ℂ (linearized p a P x) (closedBall (x:ℂ) (1/P)) := by
    intro z _
    exact analyticAt_const.mul
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp
  have hi : (x:ℂ) ∈ closedBall (x:ℂ) (1/P) := mem_closedBall_self (by positivity)
  rw [← centered_coeff,← linearized_coeff]
  have hh := coeff_bound (by positivity : 0 < 1/P) (hc.sub hl)
    (fun z hz => h.approximation hP hz) j
  unfold coeff at hh ⊢
  rw [iteratedDeriv_sub (hc x hi).contDiffAt (hl x hi).contDiffAt,sub_div] at hh
  exact hh.trans_eq (by rw [one_div,inv_pow,div_inv_eq_mul];ring)

end Window

end CLRT.Saddle

