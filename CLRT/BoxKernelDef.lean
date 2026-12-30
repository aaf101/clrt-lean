module

public import CLRT.LocalCompare
public import CLRT.WeightedConcentrationKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complex mixture for the two-box argument

In Appendix C the three Gram entries are independent complex variables.
This continuation of W allows derivative estimates directly in the entries.
-/

@[expose] public section
noncomputable section

namespace CLRT.Scale

/-- The continuation of the integrand of `eq:objective`, with X = d + z²/q. -/
def boxKernel (k : ℕ) (x : Alt) (X Q Z : ℂ) : ℂ :=
  let Y := (x.b:ℂ)^2 * Q
  let V := (x.a:ℂ)^2 * X + Y
  let H := 2 * (x.a:ℂ) * x.b * Z
  ((sphereEntire k (V + H) + sphereEntire k (V - H))/2 - sphereEntire k Y) / (x.a:ℂ)^2

/-- The complex extension of W in `eq:objective` used for `eq:tiny`. -/
def mixComplex (n : ℕ) (μ : FinitePrior Alt) (X Q Z : ℂ) : ℂ :=
  ∑ x : μ.indices, (μ.weight x : ℂ) * boxKernel (n+2) x X Q Z

/-- `eq:tiny`. The mixture is entire along every holomorphic curve in the Gram entries. -/
theorem mixComplex_diff (n : ℕ) (μ : FinitePrior Alt) {X Q W : ℂ → ℂ}
    (hX : Differentiable ℂ X) (hQ : Differentiable ℂ Q) (hW : Differentiable ℂ W) :
    Differentiable ℂ (fun t => mixComplex n μ (X t) (Q t) (W t)) := by
  have h : Differentiable ℂ (sphereEntire (n+2)) :=
    fun w => (sphereEntire_hasDerivAt 0 w).differentiableAt
  unfold mixComplex
  apply Differentiable.fun_sum
  intro x _
  simp only [boxKernel]
  fun_prop


private theorem box_argument_nonneg (a b z : ℝ) {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    0 ≤ a^2 * (d + z^2/q) + b^2 * q + 2*a*b*z := by
  have he : a^2 * (d + z^2/q) + b^2 * q + 2*a*b*z =
      a^2 * d + (a*z + b*q)^2/q := by field_simp; ring
  rw [he]
  positivity

/-- `eq:objective`. At a feasible real observation this is the original mixture. -/
theorem mixComplex_real (n : ℕ) (μ : FinitePrior Alt) {q z d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    mixComplex n μ ↑(d + z^2/q) q z = ↑(mixAt n μ ((q,z),d)) := by
  rw [mixComplex, mixAt, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp := box_argument_nonneg x.val.a x.val.b z hq hd
  have hm : 0 ≤ x.val.a^2 * (d + z^2/q) + x.val.b^2 * q - 2*x.val.a*x.val.b*z := by
    simpa only [neg_sq, mul_neg, sub_eq_add_neg] using box_argument_nonneg x.val.a x.val.b (-z) hq hd
  have hy : 0 ≤ x.val.b^2 * q := by positivity
  simp only [Bdiff,likelihoodDiff,kernel,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_ofNat]
  have hp' := sphereEntire_real (0 : Fin (n+2)) hp
  have hm' := sphereEntire_real (0 : Fin (n+2)) hm
  have hy' := sphereEntire_real (0 : Fin (n+2)) hy
  simp only [← hp',← hm',← hy',boxKernel]
  push_cast
  rfl

end CLRT.Scale
