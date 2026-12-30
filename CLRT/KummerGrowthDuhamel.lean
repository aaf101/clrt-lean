module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Duhamel's formula on straight complex segments for `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Kummer

variable {V A : ℂ → ℂ} {b : ℂ}

private def primitive (V : ℂ → ℂ) (b t z : ℂ) :=
  b * Complex.cosh (b * (t-z)) * V z + Complex.sinh (b * (t-z)) * deriv V z

private theorem primitive_deriv (hV : Differentiable ℂ V) (hD : Differentiable ℂ (deriv V))
    (he : ∀ z, deriv (deriv V) z = (b^2 + A z) * V z) (t z : ℂ) :
    HasDerivAt (primitive V b t) (Complex.sinh (b * (t-z)) * A z * V z) z := by
  have hi := ((hasDerivAt_id' z).const_sub t).const_mul b
  have hp := ((hi.ccosh.const_mul b).mul (hV z).hasDerivAt).add (hi.csinh.mul
    (hD z).hasDerivAt)
  convert hp using 1
  · rfl
  · rw [he]
    ring

/-- `eq:Kummerbound`. Exact variation of constants formula along the segment from
zero to t. The perturbation A need only be continuous. -/
theorem duhamel (hV : Differentiable ℂ V) (hD : Differentiable ℂ (deriv V))
    (h₀ : V 0 = 1) (h₁ : deriv V 0 = 0) (ha : Continuous A)
    (he : ∀ z, deriv (deriv V) z = (b^2 + A z) * V z) (t : ℂ) :
    b * (V t - Complex.cosh (b * t)) =
      ∫ x in (0:ℝ)..1, Complex.sinh (b * (t - x*t)) * A (x*t) * V (x*t) * t := by
  let F := fun x : ℝ => primitive V b t (x*t)
  let g := fun x : ℝ => Complex.sinh (b * (t - x*t)) * A (x*t) * V (x*t) * t
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    have hx := (hasDerivAt_id' (x:ℂ)).mul_const t
    rw [one_mul] at hx
    exact ((primitive_deriv hV hD he t (x*t)).comp (x:ℂ) hx).comp_ofReal
  have hcont : Continuous g := by
    have hv := hV.continuous
    unfold g
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hcont.intervalIntegrable 0 1)
  simpa [F,g,primitive,h₀,h₁,mul_sub] using hi.symm

end CLRT.Kummer
