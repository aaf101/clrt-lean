module

public import CLRT.Independence
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
Appendix B.1, `lem:exact`. In the two square-root coordinates the
ellipsoid mass has an entire extension. Use the *fixed* triangle of squared
coordinates, changing the integrand instead of the domain. Taking the
exponential in the Banach algebra of continuous functions on the triangle
allows us to prove joint analyticity directly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT

/-- Unit ellipsoid in squared radial coordinates. -/
def triangle : Set (ℝ × ℝ) :=
  {d | 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ 1}

theorem triangle_compact : IsCompact triangle := by
  have hc : IsClosed triangle :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  apply (isCompact_Icc (a := (0,0)) (b := ((1,1) : ℝ × ℝ))).of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x + y ≤ 1 at hxy
  exact ⟨⟨hx,hy⟩, show x ≤ 1 ∧ y ≤ 1 by constructor <;> linarith⟩

local instance : CompactSpace triangle := isCompact_iff_compactSpace.mp triangle_compact

private def avg (μ : Measure triangle) [IsFiniteMeasure μ] : C(triangle, ℂ) →L[ℂ] ℂ :=
  let L : C(triangle, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        ((integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
          (ae_of_all _ f.norm_coe_le_norm))
        ((integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
          (ae_of_all _ g.norm_coe_le_norm))
      map_smul' := fun c f => integral_smul c f }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm))

private def exponent (p : ℂ × ℂ) : C(triangle, ℂ) :=
  (1 - p.1^2) • (⟨fun x => ((x.val.1:ℂ)/2), by fun_prop⟩ : C(triangle, ℂ)) +
  (1 - p.2^2) • (⟨fun x => ((x.val.2:ℂ)/2), by fun_prop⟩ : C(triangle, ℂ))

private theorem exponent_analytic (p : ℂ × ℂ) : AnalyticAt ℂ exponent p :=
  ((analyticAt_const.fun_sub (analyticAt_fst.fun_pow 2)).fun_smul analyticAt_const).fun_add
    ((analyticAt_const.fun_sub (analyticAt_snd.fun_pow 2)).fun_smul analyticAt_const)

private def pairLaw (n : ℕ) := (chiSqLaw 1).prod (chiSqLaw (n+1))

private instance (n : ℕ) : IsProbabilityMeasure (pairLaw n) := by
  unfold pairLaw
  infer_instance

/-- The entire extension of the acceptance mass in `lem:exact`.
The arguments are square roots of c and X. -/
def ellipsoid (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  p.1 * p.2^(n+1) * ∫ x in triangle,
    Complex.exp ((1-p.1^2)*((x.1:ℂ)/2) + (1-p.2^2)*((x.2:ℂ)/2))
      ∂(chiSqLaw 1).prod (chiSqLaw (n+1))

private theorem ellipsoid_eq (n : ℕ) (p : ℂ × ℂ) :
    ellipsoid n p = p.1 * p.2^(n+1) * avg ((pairLaw n).comap (Subtype.val : triangle → ℝ × ℝ))
      (NormedSpace.exp (exponent p)) := by
  unfold ellipsoid
  rw [← integral_subtype_comap triangle_compact.measurableSet]
  congr 1
  change _ = ∫ x : triangle, NormedSpace.exp (exponent p) x ∂(pairLaw n).comap Subtype.val
  apply integral_congr_ae
  apply ae_of_all
  intro x
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (ContinuousMap.evalCLM ℂ (M := ℂ) x).continuous
    (exponent p)).symm

theorem ellipsoid_analytic (n : ℕ) (p : ℂ × ℂ) : AnalyticAt ℂ (ellipsoid n) p := by
  rw [funext (ellipsoid_eq n)]
  let μ := (pairLaw n).comap (Subtype.val : triangle → ℝ × ℝ)
  have h : AnalyticAt ℂ (fun x => NormedSpace.exp (exponent x)) p :=
    (NormedSpace.exp_analytic _).comp (exponent_analytic p)
  exact (analyticAt_fst.fun_mul (analyticAt_snd.fun_pow (n+1))).fun_mul
    (((avg μ).analyticAt _).comp h)

end CLRT
