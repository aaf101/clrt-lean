module

public import CLRT.VolterraKernelConv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The analytic kernel series of `lem:flat`. -/

@[expose] public section
noncomputable section
open Metric Filter
namespace CLRT.Volterra

/-- `lem:flat`. The sum starts at j = 1 because the constant term of the
Taylor expansion acts directly, outside the convolution. -/
def kernel (F : ℂ → ℂ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑' j, a (j+1) * conv F (j+1) z

theorem kernel_zero (F : ℂ → ℂ) (a : ℕ → ℂ) : kernel F a 0 = a 1 * F 0 := by
  rw [kernel,tsum_eq_single 0]
  · rw [conv_one]
  · intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => simp [conv_zero]

variable {F : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ} {R C A D N : ℝ}

private theorem term_bound (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) (hz : z ∈ ball (0:ℂ) R)
    {r : ℝ} (hr : ‖z‖ ≤ r) (j : ℕ) :
    ‖a (j+1) * conv F (j+1) z‖ ≤ D*A*C*N * ((A*C*r)^j / j.factorial) := by
  rw [norm_mul]
  refine (mul_le_mul (ha _) (conv_bound hC hF j z hz) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = D*A*C*N * ((A*C*‖z‖)^j / j.factorial) := by simp only [pow_succ,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hr (by positivity)) _) (by positivity)) (by positivity)

/-- `lem:flat`. Absolute summability of the convolution kernel at each point. -/
theorem kernel_summable (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) (hz : z ∈ ball (0:ℂ) R) :
    Summable (fun j => a (j+1) * conv F (j+1) z) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (A*C*‖z‖)).mul_left (D*A*C*N))
    (term_bound hC hD hA hN hF ha hz le_rfl)

/-- `lem:flat`. The exponential bound applies to the sum of absolute values as well. -/
theorem kernel_absolute (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) (hz : z ∈ ball (0:ℂ) R) :
    (∑' j, ‖a (j+1) * conv F (j+1) z‖) ≤ D*A*C*N * Real.exp (A*C*‖z‖) := by
  have hb := term_bound hC hD hA hN hF ha hz le_rfl
  have hi := (Real.summable_pow_div_factorial (A*C*‖z‖)).mul_left (D*A*C*N)
  have hj := (kernel_summable hC hD hA hN hF ha hz).norm
  refine (hj.tsum_le_tsum hb hi).trans_eq ?_
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- `lem:flat`. A uniform geometric coefficient bound gives an exponential
upper bound in the length of the integration segment. -/
theorem kernel_bound (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) (hz : z ∈ ball (0:ℂ) R) :
    ‖kernel F a z‖ ≤ D*A*C*N * Real.exp (A*C*‖z‖) :=
  (norm_tsum_le_tsum_norm (kernel_summable hC hD hA hN hF ha hz).norm).trans
    (kernel_absolute hC hD hA hN hF ha hz)

/-- `lem:flat`. Uniform convergence on the entire bounded disk. -/
theorem kernel_uniform (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) :
    TendstoUniformlyOn (fun n z => ∑ j ∈ Finset.range n, a (j+1) * conv F (j+1) z)
      (kernel F a) atTop (ball (0:ℂ) R) :=
  tendstoUniformlyOn_tsum_nat (f := fun j z => a (j+1) * conv F (j+1) z)
    ((Real.summable_pow_div_factorial (A*C*R)).mul_left (D*A*C*N))
    (fun j z hz => term_bound hC hD hA hN hF ha hz
      (by simpa only [mem_ball,dist_zero_right] using (mem_ball.mp hz).le) j)

/-- `lem:flat`. The convergent series supplies a holomorphic function of the
segment endpoint. -/
theorem kernel_analytic (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R)) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ D * A^j * N) :
    AnalyticOnNhd ℂ (kernel F a) (ball (0:ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j z => a (j+1) * conv F (j+1) z)
    ((Real.summable_pow_div_factorial (A*C*R)).mul_left (D*A*C*N))
    (fun j => (conv_analytic hC hf hF j).differentiableOn.const_mul _)
    isOpen_ball (fun j z hz => term_bound hC hD hA hN hF ha hz
      (by simpa only [dist_zero_right] using (mem_ball.mp hz).le) j)

end CLRT.Volterra
