module

public import CLRT.FavorDivergence
public import CLRT.FavorMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Integration by parts for the antiderivative in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real WithLp

variable {n : ℕ} {i : Fin (n+2)} {v u : Fin (n+2) → ℝ}

variable {f K H : ℝ → ℝ}

theorem transform_cont {k : ℕ} (j : Fin k) : Continuous (sphereF j) := by
  have ht : ContinuousOn (sphereF j) (Ici 0) :=
    fun _ hx => (sphereF_hasDerivWithinAt j 0 hx).continuousWithinAt
  have he : sphereF j = sphereF j ∘ (fun x => (√x)^2) := by
    funext x
    simp only [Function.comp_apply,sphereF,sqrt_sq (sqrt_nonneg _)]
  exact he.symm ▸ ht.comp_continuous (continuous_sqrt.pow 2) (fun _ => sq_nonneg _)

theorem slope_cont (n : ℕ) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => slope n a p.1 p.2.1 p.2.2) := by
  have h := transform_cont (0 : Fin (n+3))
  unfold slope
  fun_prop

theorem primitive_cont (n : ℕ) (a B : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => primitive n a B p.1 p.2.1 p.2.2) := by
  have h := transform_cont (0 : Fin (n+3))
  unfold primitive slope
  fun_prop

theorem primitive_deriv (n : ℕ) (a B d r x : ℝ) :
    HasDerivAt (primitive n a B d r) (exp (B*x) * slope n a d r x) x := by
  have h := transform_cont (0 : Fin (n+3))
  have he : Continuous (fun y => exp (B*y) * slope n a d r y) := by
    unfold slope
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _)
    he.stronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt

/-- `sec:angular`. Move the derivative from the angular likelihood to
the tangent field. The integrals use uniform spherical probability. -/
theorem transfer (hf : ∀ x ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ f x)
    (hd : ContinuousOn (deriv f) (Icc (-1:ℝ) 1)) (hu : colSq u = 1) (a B d r : ℝ) :
    (∫ v, colDot (field n f v) u * (exp (B*colDot v u) * slope n a d r (colDot v u))
      ∂directions (n+2)) =
    ∫ v, negDiv n f (v 0) * primitive n a B d r (colDot v u) ∂directions (n+2) := by
  have hc := transform_cont (0 : Fin (n+3))
  exact integration_by_parts (H := fun x => exp (B*x)*slope n a d r x) hf hd
    (fun x _ => primitive_deriv n a B d r x) (by unfold slope; fun_prop) hu

end CLRT.Favor
