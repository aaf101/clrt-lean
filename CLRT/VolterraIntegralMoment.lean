module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform integral estimates for the Volterra equation

Write one as t + (1-t). The first part absorbs the possible singularity
at zero. The second part is bounded by u exp(-u) ≤ 1 with u = y(1-t).
This gives the explicit constant 1 + 1/a₀ without splitting the domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set intervalIntegral
namespace CLRT.Volterra

/-- `eq:volterra`. The mass of the power kernel for real parameters. -/
theorem rpow_mass {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..1, t^(a-1)) = 1/a := by
  rw [integral_rpow (Or.inl (by linarith : -1 < a-1)),sub_add_cancel,Real.one_rpow,
    Real.zero_rpow ha.ne',sub_zero]

/-- `eq:volterra`. The mass at zero exactly cancels the complex
normalization of the first row of the kernel. -/
theorem cpow_mass {ω : ℂ} (hω : 0 < ω.re) :
    (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1)) = ω⁻¹ := by
  have h : -1 < (ω-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hn : ω ≠ 0 := by rintro rfl; simp at hω
  rw [integral_cpow (Or.inl h),sub_add_cancel,Complex.ofReal_one,Complex.one_cpow,
    Complex.ofReal_zero,Complex.zero_cpow hn,sub_zero,one_div]

private theorem exponential_mass (y : ℝ) :
    (∫ t in (0:ℝ)..1, y * Real.exp (-y*(1-t))) = 1 - Real.exp (-y) := by
  simp_rw [show ∀ t : ℝ, -y*(1-t) = y*t-y from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul,mul_integral_comp_mul_sub,integral_exp,mul_one,sub_self,mul_zero,
    zero_sub,Real.exp_zero]

private theorem pointwise {a y t : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    y * (t^(a-1) * Real.exp (-y*(1-t))) ≤ y * Real.exp (-y*(1-t)) + t^(a-1) := by
  let u := y*(1-t)
  have he : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp u]
  have ht' : t^(a-1) * t ≤ 1 := by
    rw [Real.rpow_sub_one ht.1.ne',div_mul_cancel₀ _ ht.1.ne']
    exact Real.rpow_le_one ht.1.le ht.2.le ha.le
  rw [neg_mul]
  calc
    _ = t^(a-1) * t * (y * Real.exp (-u)) + t^(a-1) * (u * Real.exp (-u)) := by
      unfold u
      ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (by positivity) ht')
      (mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) he)

/-- `lem:flat`. Explicit uniform bound for the weighted integral in
the contraction estimate, including zero scale. -/
theorem moment_estimate {a₀ a y : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hy : 0 ≤ y) :
    y * (∫ t in (0:ℝ)..1, t^(a-1) * Real.exp (-y*(1-t))) ≤ 1 + 1/a₀ := by
  have hi := intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < a-1)
  have he : Continuous (fun t : ℝ => Real.exp (-y*(1-t))) := by fun_prop
  have hg := (he.intervalIntegrable (0:ℝ) 1 (μ := volume)).const_mul y
  rw [← intervalIntegral.integral_const_mul]
  refine (integral_mono_on_of_le_Ioo zero_le_one
    ((hi.mul_continuousOn he.continuousOn).const_mul y) (hg.add hi)
    (fun _ ht => pointwise (ha₀.trans_le ha) hy ht)).trans ?_
  rw [intervalIntegral.integral_add hg hi,exponential_mass,rpow_mass (ha₀.trans_le ha)]
  exact add_le_add (sub_le_self _ (Real.exp_pos _).le) (one_div_le_one_div_of_le ha₀ ha)

/-- `lem:flat`. The moment constant depends only on the lower bound on
the real part of the exponent. -/
theorem moment_bound {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ a₀, ∀ y ≥ (0:ℝ),
      y * (∫ t in (0:ℝ)..1, t^(a-1) * Real.exp (-y*(1-t))) ≤ C :=
  ⟨1+1/a₀,by positivity,fun _ ha _ hy => moment_estimate ha₀ ha hy⟩

/-- `lem:flat`. Rescaling by x = √N η in the higher rows gives a
contraction constant independent of N and of the upper endpoint. -/
theorem scaled_bound {a₀ a x L D : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hx : 0 ≤ x) (hL : D < L) :
    x * (∫ t in (0:ℝ)..1, t^(a-1) * Real.exp (-(L-D)*x*(1-t))) ≤ (1+1/a₀)/(L-D) := by
  rw [le_div_iff₀' (sub_pos.mpr hL),← mul_assoc]
  simpa only [neg_mul] using moment_estimate ha₀ ha (mul_nonneg (sub_nonneg.mpr hL.le) hx)

end CLRT.Volterra
