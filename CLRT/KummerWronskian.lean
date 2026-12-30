module

public import CLRT.KummerReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Simplicity of the zero before `lem:angular`

The Wronskian identity for the rescaled equation gives uniqueness by
positivity up to the first zero. Taking a limit in that identity rules
out a multiple zero in the parameter.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Kummer

private def J (s r : ℂ) (t : ℝ) := ∫ w : ℝ in 0..t, V s w * V r w

private theorem cont_J (s : ℂ) (t : ℝ) : Continuous (fun r : ℂ => J s r t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (r : ℂ) (w : ℝ) => V s w * V r w)
  change Continuous (fun p : ℂ × ℝ => V s p.2 * V p.1 p.2)
  apply Continuous.mul ((entire_V s).continuous.comp (Complex.continuous_ofReal.comp continuous_snd))
  unfold V
  exact Continuous.mul (by fun_prop)
    (continuous_M.comp (continuous_fst.prodMk (show Continuous (fun p : ℂ × ℝ => (p.2:ℂ)^2) by fun_prop)))

private theorem wronskian (s r : ℂ) (t : ℝ) :
    V s t * deriv (V r) t - deriv (V s) t * V r t = 4 * (r-s) * J s r t := by
  let f (u : ℝ) := V s u * deriv (V r) u - deriv (V s) u * V r u
  let g (u : ℝ) := 4 * (r-s) * (V s u * V r u)
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have h := (((entire_V s u).hasDerivAt.comp_ofReal).fun_mul
      (entire_deriv_V r u).hasDerivAt.comp_ofReal).fun_sub
      (((entire_deriv_V s u).hasDerivAt.comp_ofReal).fun_mul
        (entire_V r u).hasDerivAt.comp_ofReal)
    unfold g
    convert h using 1
    rw [ode_V, ode_V]
    ring
  have hc : Continuous g := continuous_const.mul
    (((entire_V s).continuous.comp Complex.continuous_ofReal).mul
      ((entire_V r).continuous.comp Complex.continuous_ofReal))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable 0 t)
  simpa only [f,g,Complex.ofReal_zero,V_zero,deriv_V_zero,mul_zero,zero_mul,
    sub_zero,intervalIntegral.integral_const_mul,J] using he.symm

private theorem real_V (s t : ℝ) :
    V s t = ↑(Real.exp (-t^2/2) * (M s ↑(t^2)).re) := by
  have he : ↑(M s ↑(t^2)).re = M s ↑(t^2) := by
    exact Complex.ext rfl (real_M s (t^2)).symm
  rw [Complex.ofReal_mul,he,Complex.ofReal_exp,V]
  push_cast
  rfl

private theorem positive_J {s r t : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0)
    (hr : r ∈ Ioo (-1:ℝ) 0) (ht : 0 < t) (h₁ : M s ↑(t^2) = 0)
    (h₂ : M r ↑(t^2) = 0) : J s r t ≠ 0 := by
  let f (a u : ℝ) := Real.exp (-u^2/2) * (M a ↑(u^2)).re
  have hc (a : ℝ) : Continuous (f a) := by
    exact Continuous.mul (by fun_prop)
      (Complex.continuous_re.comp ((entire_x a).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_id'.pow 2))))
  have hp (a : ℝ) (ha : a ∈ Ioo (-1:ℝ) 0) (h : M a ↑(t^2) = 0)
      (u : ℝ) (hu : u ∈ Ioc 0 t) : 0 ≤ f a u := by
    apply mul_nonneg (Real.exp_pos _).le
    have hle := (decreasing_M ha).antitoneOn (mem_Ici.mpr (sq_nonneg u))
      (mem_Ici.mpr (sq_nonneg t)) (pow_le_pow_left₀ hu.1.le hu.2 2)
    simpa only [h,Complex.zero_re] using hle
  have hi : 0 < ∫ w : ℝ in 0..t, f s w * f r w := by
    apply intervalIntegral.integral_pos ht ((hc s).mul (hc r)).continuousOn
      (fun u hu => mul_nonneg (hp s hs h₁ u hu) (hp r hr h₂ u hu))
    exact ⟨0,⟨le_rfl,ht.le⟩,by simp [f,M_zero]⟩
  have he (u : ℝ) : V s u * V r u = ↑(f s u * f r u) := by
    rw [real_V,real_V,← Complex.ofReal_mul]
  unfold J
  simp_rw [he]
  rw [intervalIntegral.integral_ofReal]
  exact Complex.ofReal_ne_zero.mpr hi.ne'

private theorem V_at_root {s x : ℝ} (hx : 0 < x) (h : M s x = 0) :
    V s (Real.sqrt x) = 0 := by
  rw [V,← Complex.ofReal_pow,Real.sq_sqrt hx.le,h,mul_zero]

/-- Real uniqueness of the parameter zero preceding `lem:angular`. -/
theorem unique_root (x : ℝ) (hx : 1/2 < x) :
    ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0 := by
  obtain ⟨s,hs,h₁⟩ := exists_root hx
  refine ⟨s,⟨hs,h₁⟩,?_⟩
  rintro r ⟨hr,h₂⟩
  have hx' : 0 < x := by linarith
  have hj := positive_J hs hr (Real.sqrt_pos.mpr hx')
    (by rwa [Real.sq_sqrt hx'.le]) (by rwa [Real.sq_sqrt hx'.le])
  have he := wronskian s r (Real.sqrt x)
  rw [V_at_root hx' h₁,V_at_root hx' h₂,zero_mul,mul_zero,sub_zero] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_right hj
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num)))

private theorem wronskian_limit {s : ℂ} {t : ℝ} (h : V s t = 0) :
    -deriv (V s) t * (Complex.exp (-(t:ℂ)^2/2) *
      deriv (fun r : ℂ => M r ((t:ℂ)^2)) s) = 4 * J s s t := by
  have hd := ((entire_s ((t:ℂ)^2) s).hasDerivAt.const_mul (Complex.exp (-(t:ℂ)^2/2)))
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hd).const_mul (-deriv (V s) t)
  have h₂ : Tendsto (fun r : ℂ => J s r t) (𝓝[≠] s) (𝓝 (J s s t)) :=
    (cont_J s t).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.const_mul 4) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hne : r - s ≠ 0 := sub_ne_zero.mpr hr
  rw [slope_def_field]
  change -deriv (V s) t * ((V r t - V s t) / (r-s)) = _
  rw [h,sub_zero,← mul_div_assoc,div_eq_iff hne]
  have he := wronskian s r t
  rw [h,zero_mul] at he
  linear_combination he

/-- Nonvanishing derivative with respect to the first argument
at the real zero in `sec:logproof`, before `lem:angular`. -/
theorem simple_root (s x : ℝ) (hx : 1/2 < x)
    (hs : s ∈ Ioo (-1:ℝ) 0) (h : M s x = 0) :
    deriv (fun r : ℂ => M r x) s ≠ 0 := by
  have hx' : 0 < x := by linarith
  have hz : M s ↑((Real.sqrt x)^2) = 0 := by rwa [Real.sq_sqrt hx'.le]
  have hj := positive_J hs hs (Real.sqrt_pos.mpr hx') hz hz
  have he := wronskian_limit (V_at_root hx' h)
  intro hd
  simp only [← Complex.ofReal_pow,Real.sq_sqrt hx'.le,hd,mul_zero] at he
  exact hj ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))

end CLRT.Kummer
