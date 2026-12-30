module

public import CLRT.KummerSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kummer's equation in the angular kernel

For `eq:Kummerbound`, differentiate the entire series on compact disks
and rescale its argument to remove the first derivative.
-/

@[expose] public section
noncomputable section
open Metric
namespace CLRT.Kummer

private theorem power_derivative {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ x : ℂ, HasSum (fun j => c j * x^j) (F x)) (x : ℂ) :
    HasSum (fun j : ℕ => c (j+1) * ((j:ℂ)+1) * x^j) (deriv F x) := by
  let R := ‖x‖ + 1
  let g := fun j : ℕ => fun z : ℂ => c j * z^j
  have hR : 0 < R := by unfold R; positivity
  have hsum : Summable (fun j => ‖c j * (R:ℂ)^j‖) := (hf R).summable.norm
  have hbound (j : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖g j z‖ ≤ ‖c j * (R:ℂ)^j‖ := by
    rw [mem_ball, dist_zero_right] at hz
    simp only [g, norm_mul, norm_pow, Complex.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le j) (norm_nonneg _)
  have hx : x ∈ ball (0:ℂ) R := by rw [mem_ball, dist_zero_right]; unfold R; linarith
  have h := Complex.hasSum_deriv_of_summable_norm (F := g) hsum
    (fun i => by unfold g; fun_prop) isOpen_ball hbound hx
  have he : (fun z => ∑' j, g j z) = F := funext fun z => (hf z).tsum_eq
  rw [he, ← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  have hzero : deriv (g 0) x = 0 := by simp [g]
  rw [hzero, sub_zero] at h
  apply h.congr_fun
  intro j
  simpa only [g, Nat.add_sub_cancel, Nat.cast_succ, mul_assoc] using
    ((hasDerivAt_pow (j+1) x).const_mul (c (j+1))).deriv.symm

private theorem euler_series {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ x : ℂ, HasSum (fun j => c j * x^j) (F x)) (x : ℂ) :
    HasSum (fun j : ℕ => j * c j * x^j) (x * deriv F x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero,
    zero_mul, zero_mul, sub_zero]
  apply ((power_derivative hf x).mul_left x).congr_fun
  intro j
  rw [pow_succ, Nat.cast_succ]
  ring

private theorem equation (s x : ℂ)
    (hm : ∀ w : ℂ, HasSum (fun j => coeff s j * w^j) (M s w))
    (hd : ∀ w : ℂ, HasSum (fun j : ℕ => coeff s (j+1) * ((j:ℂ)+1) * w^j)
      (deriv (M s) w)) :
    x * deriv (deriv (M s)) x + (1/2-x)*deriv (M s) x = s*M s x := by
  have h₁ := (euler_series hd x).add ((hd x).mul_left (1/2))
  have h₂ := ((hm x).mul_left s).add (euler_series hm x)
  rw [sub_mul, ← add_sub_assoc, sub_eq_iff_eq_add]
  apply h₁.unique
  apply h₂.congr_fun
  intro j
  linear_combination x^j * coeff_succ s j

private theorem deriv_sq (t : ℂ) : HasDerivAt (fun y : ℂ => y^2) (2*t) t := by
  simpa using hasDerivAt_pow 2 t

private theorem deriv_weight (t : ℂ) :
    HasDerivAt (fun y : ℂ => Complex.exp (-y^2/2)) (-(Complex.exp (-t^2/2)*t)) t := by
  have h := ((deriv_sq t).fun_neg.div_const 2).cexp
  convert h using 1
  ring

/-- `eq:Kummerbound`. Gaussian rescaling of Kummer's function. -/
def V (s t : ℂ) := Complex.exp (-t^2/2)*M s (t^2)

/-- `eq:Kummerbound`. The rescaled initial value. -/
theorem V_zero (s : ℂ) : V s 0 = 1 := by simp [V, M_zero]

private theorem rescale_derivative (s : ℂ) (hf : Differentiable ℂ (M s)) :
    deriv (V s) = fun t => Complex.exp (-t^2/2) * t * (2*deriv (M s) (t^2) - M s (t^2)) := by
  funext t
  have h := (deriv_weight t).fun_mul
    ((hf (t^2)).hasDerivAt.comp t (deriv_sq t))
  refine h.deriv.trans ?_
  simp only [Function.comp_apply]
  ring

private theorem rescale_equation (s t : ℂ) (hf : Differentiable ℂ (M s))
    (he : ∀ x, x * deriv (deriv (M s)) x + (1/2-x)*deriv (M s) x = s*M s x) :
    deriv (deriv (V s)) t = (4*s-1+t^2) * V s t := by
  have h := ((deriv_weight t).fun_mul (hasDerivAt_id' t)).fun_mul
    ((((hf.deriv (t^2)).hasDerivAt.comp t (deriv_sq t)).const_mul 2).fun_sub
      ((hf (t^2)).hasDerivAt.comp t (deriv_sq t)))
  rw [rescale_derivative s hf]
  refine h.deriv.trans ?_
  simp only [Function.comp_apply, V]
  linear_combination 4*Complex.exp (-t^2/2) * he (t^2)

private theorem series_M (s x : ℂ) : HasSum (fun j => coeff s j * x^j) (M s x) :=
  (summable_M s x).hasSum

/-- `eq:Kummerbound`. First derivative in x at fixed
parameter s. -/
theorem hasSum_deriv_M (s x : ℂ) :
    HasSum (fun j : ℕ => coeff s (j+1) * ((j:ℂ)+1) * x^j) (deriv (M s) x) :=
  power_derivative (series_M s) x

/-- `eq:Kummerbound`. Second derivative in x at fixed parameter s. -/
theorem hasSum_deriv2_M (s x : ℂ) :
    HasSum (fun j : ℕ => coeff s (j+2) * ((j:ℂ)+2) * ((j:ℂ)+1) * x^j)
      (deriv (deriv (M s)) x) := by
  apply (power_derivative (hasSum_deriv_M s) x).congr_fun
  intro j
  rw [Nat.cast_succ, add_assoc (j:ℂ), one_add_one_eq_two]

/-- `eq:Kummerbound`. Kummer's differential equation, including x = 0. -/
theorem ode_M (s x : ℂ) :
    x * deriv (deriv (M s)) x + (1/2-x)*deriv (M s) x = s*M s x :=
  equation s x (series_M s) (hasSum_deriv_M s)

/-- `eq:Kummerbound`. The Gaussian rescaling is entire in t. -/
theorem entire_V (s : ℂ) : Differentiable ℂ (V s) := by
  unfold V
  exact Differentiable.mul (by fun_prop) ((entire_x s).comp (by fun_prop))

/-- `eq:Kummerbound`. The derivative of the rescaling is entire. -/
theorem entire_deriv_V (s : ℂ) : Differentiable ℂ (deriv (V s)) :=
  (entire_V s).deriv

/-- `eq:Kummerbound`. Evenness gives zero initial slope. -/
theorem deriv_V_zero (s : ℂ) : deriv (V s) 0 = 0 := by
  rw [rescale_derivative s (entire_x s)]
  simp

/-- `eq:Kummerbound`. The rescaling eliminates the first derivative.
Substituting s+m yields the differential equation for the mth kernel. -/
theorem ode_V (s t : ℂ) :
    deriv (deriv (V s)) t = (4*s-1+t^2) * V s t :=
  rescale_equation s t (entire_x s) (ode_M s)

end CLRT.Kummer
