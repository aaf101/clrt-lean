module

public import CLRT.AngularFiniteBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Moving a derivative in the finite part integral

At the lower endpoint, use the primitive x^s (u(x) − u(0)).
This primitive vanishes at zero for Re s > −1. The explicit constant
in the finite part restores the omitted term at the upper endpoint.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Kummer

variable {s z : ℂ} {v L : ℝ} {u u' g g' : ℝ → ℂ}

private theorem centered_cont (hs : -1 < s.re)
    (hc : ContinuousOn u (Icc 0 v)) (hb : ∀ x ∈ Icc 0 v, ‖u x - u 0‖ ≤ L*x) :
    ContinuousOn (fun x : ℝ => (x:ℂ)^s * (u x - u 0)) (Icc 0 v) := by
  intro x hx
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    have hi : 0 < s.re+1 := by linarith only [hs]
    have ht : Tendsto (fun x : ℝ => L*x^(s.re+1)) (𝓝[Icc 0 v] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (s.re+1) (.inr hi.le)).tendsto.const_mul L
      rw [Real.zero_rpow hi.ne',mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    unfold ContinuousWithinAt
    simp only [sub_self,mul_zero]
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx.1.eq_or_lt with he|hp
    · simp [← he,Real.zero_rpow hi.ne']
    · rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp,Real.rpow_add_one hp.ne']
      exact (mul_le_mul_of_nonneg_left (hb x hx) (Real.rpow_nonneg hp.le _)).trans_eq
        (by ring)
  · exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr hp)).continuousWithinAt.mul
        ((hc _ hx).sub continuousWithinAt_const)

private theorem centered_deriv {x : ℝ} (hx : 0 < x) (h₀ : s ≠ 0)
    (hd : HasDerivAt u (u' x) x) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^s * (u t - u 0))
      (s * ((x:ℂ)^(s-1) * (u x - u 0)) + (x:ℂ)^s * u' x) x := by
  rw [← mul_assoc]
  exact (hasDerivAt_ofReal_cpow_const hx.ne' h₀).fun_mul (hd.sub_const _)

private theorem linear_at_zero (hv : 0 < v)
    (hd : ∀ x ∈ Icc 0 v, HasDerivAt u (u' x) x)
    (hc : ContinuousOn u' (Icc 0 v)) :
    ∃ L : ℝ, ∀ x ∈ Icc 0 v, ‖u x - u 0‖ ≤ L*x := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨L,fun x hx => ?_⟩
  have h := (convex_Icc (0:ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hL (left_mem_Icc.mpr hv.le) hx
  simpa only [sub_zero, Real.norm_of_nonneg hx.1] using h

/-- `lem:angular`. Integration of the derivative of x^s u(x),
retaining the finite part at the lower endpoint. -/
theorem finitePart_deriv (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (hd : ∀ x ∈ Icc 0 v, HasDerivAt u (u' x) x)
    (hc : ContinuousOn u' (Icc 0 v)) :
    s * finitePart s v u + (∫ x in (0:ℝ)..v, (x:ℂ)^s * u' x) = (v:ℂ)^s * u v := by
  obtain ⟨L,hL⟩ := linear_at_zero hv hd hc
  have hu : ContinuousOn u (Icc 0 v) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have h₁ := (finitePart_integrable hs hv hu hL).const_mul s
  have h₂ := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) hs).mul_continuousOn
    (g := u') (by rwa [uIcc_of_le hv.le])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le
    (centered_cont hs hu hL)
    (fun x hx => centered_deriv hx.1 h₀ (hd x (Ioo_subset_Icc_self hx))) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul] at h
  simp only [sub_self,mul_zero,sub_zero] at h
  rw [finitePart,mul_add,mul_div_cancel₀ _ h₀]
  linear_combination h

private theorem split_integral (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (hu : ContinuousOn u (Icc 0 v))
    (hb : ∀ x ∈ Icc 0 v, ‖u x - u 0‖ ≤ L*x)
    (hc : ContinuousOn u' (Icc 0 v)) :
    finitePart s v (fun x => s*u x + (x:ℂ)*u' x) =
      s * finitePart s v u + ∫ x in (0:ℝ)..v, (x:ℂ)^s * u' x := by
  have h₁ := (finitePart_integrable hs hv hu hb).const_mul s
  have h₂ := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) hs).mul_continuousOn
    (g := u') (by rwa [uIcc_of_le hv.le])
  have he (x : ℝ) : (x:ℂ)^(s-1) * ((s*u x + (x:ℂ)*u' x) - s*u 0) =
      s * ((x:ℂ)^(s-1) * (u x - u 0)) + (x:ℂ)^s * u' x := by
    by_cases hx : x = 0
    · simp [hx,Complex.zero_cpow h₀]
    · have hn := Complex.ofReal_ne_zero.mpr hx
      rw [Complex.cpow_sub _ _ hn,Complex.cpow_one]
      field_simp
      ring
  simp only [finitePart,Complex.ofReal_zero,zero_mul,add_zero,he]
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul]
  ring

private theorem ibp_shifted (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (hd : ∀ x ∈ Icc 0 v, HasDerivAt u (u' x - z * u x) x)
    (hc : ContinuousOn u' (Icc 0 v)) :
    finitePart s v (fun x => s*u x + (x:ℂ)*u' x) =
      (v:ℂ)^s * u v + z * ∫ x in (0:ℝ)..v, (x:ℂ)^s * u x := by
  have hu : ContinuousOn u (Icc 0 v) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hshift : ContinuousOn (fun x => u' x - z * u x) (Icc 0 v) :=
    hc.sub (continuousOn_const.mul hu)
  obtain ⟨L,hL⟩ := linear_at_zero hv hd hshift
  rw [split_integral hs h₀ hv hu hL hc]
  have h := finitePart_deriv hs h₀ hv hd hshift
  have hp := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) hs
  have h₁ := hp.mul_continuousOn (g := u') (by rwa [uIcc_of_le hv.le])
  have h₂ := (hp.mul_continuousOn (g := u) (by rwa [uIcc_of_le hv.le])).const_mul z
  simp_rw [mul_sub, mul_left_comm _ z (u _)] at h
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul] at h
  linear_combination h

/-- `lem:angular`. Moving a derivative from the angular factor onto the
exponential gives the upper endpoint and an ordinary convergent integral.
The cancellation at zero is valid throughout Re s > −1, s ≠ 0. -/
theorem finitePart_ibp (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v) (z : ℂ)
    {g g' : ℝ → ℂ} (hg : ∀ x ∈ Icc 0 v, HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (Icc 0 v)) :
    finitePart s v (fun x => Complex.exp (-z*x) * (s*g x + (x:ℂ)*g' x)) =
      (v:ℂ)^s * Complex.exp (-z*v) * g v +
        z * ∫ x in (0:ℝ)..v, (x:ℂ)^s * Complex.exp (-z*x) * g x := by
  let u := fun x : ℝ => Complex.exp (-z*x) * g x
  let w := fun x : ℝ => Complex.exp (-z*x) * g' x
  have hd (x : ℝ) (hx : x ∈ Icc 0 v) : HasDerivAt u (w x - z * u x) x := by
    have h := (((hasDerivAt_id' x).ofReal_comp.const_mul (-z)).cexp).fun_mul (hg x hx)
    convert h using 1
    unfold u w
    simp only [Complex.ofReal_one,mul_one]
    ring
  have hw : ContinuousOn w (Icc 0 v) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Complex.exp (-z*x)) (Icc 0 v)).mul hc
  have h := ibp_shifted hs h₀ hv hd hw
  have he (x : ℝ) : Complex.exp (-z*x)*(s*g x + (x:ℂ)*g' x) =
      s*u x + (x:ℂ)*w x := by unfold u w; ring
  simp_rw [he]
  simpa only [u,mul_assoc] using h

end CLRT.Kummer
