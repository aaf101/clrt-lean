module

public import CLRT.KummerODE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Kummer transformation

The change of variable t ↦ i t and parameter s ↦ 1/2-s preserves
the differential equation in `eq:Kummerbound`. The Wronskian vanishes,
so the solutions agree near zero and therefore everywhere.
-/

@[expose] public section
noncomputable section
open Metric Set Filter Topology
namespace CLRT.Kummer

variable {f g q : ℂ → ℂ}

private theorem wronskian_zero (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hdf : deriv f 0 = 0) (hdg : deriv g 0 = 0)
    (he : ∀ z, deriv (deriv f) z = q z * f z)
    (he' : ∀ z, deriv (deriv g) z = q z * g z) (z : ℂ) :
    deriv f z * g z - f z * deriv g z = 0 := by
  let W := fun t => deriv f t * g t - f t * deriv g t
  have hd (t : ℂ) : HasDerivAt W 0 t := by
    have h := (((hf.deriv t).hasDerivAt).fun_mul (hg t).hasDerivAt).fun_sub
      ((hf t).hasDerivAt.fun_mul (hg.deriv t).hasDerivAt)
    rw [he t,he' t] at h
    convert h using 1
    ring
  have hw := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) z 0
  exact hw.trans (by simp [W,hdf,hdg])

private theorem same_solution (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (hdf : deriv f 0 = 0) (hdg : deriv g 0 = 0)
    (he : ∀ z, deriv (deriv f) z = q z * f z)
    (he' : ∀ z, deriv (deriv g) z = q z * g z) : f = g := by
  have haf : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hag : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  apply haf.eq_of_eventuallyEq hag (z₀ := (0:ℂ))
  have hne : ∀ᶠ z in 𝓝 0, g z ≠ 0 :=
    (hg 0).continuousAt.eventually_ne (by simp [hg₀])
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hne
  have hderiv (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt (f/g) 0 z := by
    have h := (hf z).hasDerivAt.div (hg z).hasDerivAt (hb hz)
    rw [wronskian_zero hf hg hdf hdg he he' z,zero_div] at h
    exact h
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  have hh := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) r).isPreconnected
    (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hderiv y hy).deriv) hz (mem_ball_self hr)
  rw [Pi.div_apply, Pi.div_apply, hf₀, hg₀, div_one] at hh
  exact (div_eq_one_iff_eq (hb hz)).mp hh

private theorem rotate_derivative (hf : Differentiable ℂ f) (u : ℂ) :
    deriv (fun z => f (u*z)) = fun z => deriv f (u*z) * u := by
  funext z
  have h := (hf (u*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul u)
  rw [mul_one] at h
  exact h.deriv

private theorem rotate_equation (s t : ℂ) :
    deriv (deriv (fun z => V (1/2-s) (Complex.I*z))) t =
      (4*s-1+t^2) * V (1/2-s) (Complex.I*t) := by
  rw [rotate_derivative (entire_V _)]
  have hd := (entire_deriv_V (1/2-s)).comp
    (show Differentiable ℂ (fun z => Complex.I*z) by fun_prop)
  refine ((hd t).hasDerivAt.mul_const Complex.I).deriv.trans ?_
  rw [Function.comp_def, rotate_derivative (entire_deriv_V _)]
  dsimp only
  rw [ode_V]
  rw [mul_pow, Complex.I_sq, mul_assoc _ Complex.I Complex.I, ← sq, Complex.I_sq]
  ring

private theorem rotated_V (s t : ℂ) : V s t = V (1/2-s) (Complex.I*t) := by
  have hh : Differentiable ℂ (fun z => V (1/2-s) (Complex.I*z)) :=
    (entire_V (1/2-s)).comp (by fun_prop)
  refine congrFun (same_solution (q := fun z => 4*s-1+z^2) (entire_V s) hh
    (V_zero s) ?_ (deriv_V_zero s) ?_ (ode_V s) (rotate_equation s)) t
  · simp [V_zero]
  · rw [rotate_derivative (entire_V _)]
    simp [deriv_V_zero]

/-- `lem:angular`. Kummer's transformation for all complex parameters
and arguments, including the cases of terminating series. -/
theorem transform (s x : ℂ) : M s x = Complex.exp x * M (1/2-s) (-x) := by
  let t := x^(1/2:ℂ)
  have hsq : t^2 = x := by
    unfold t
    rw [← Complex.cpow_mul_nat]
    norm_num
  have h := rotated_V s t
  rw [V,V,mul_pow,Complex.I_sq,hsq,neg_one_mul] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-x/2))
  rw [h, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end CLRT.Kummer
