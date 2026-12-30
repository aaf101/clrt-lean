module

public import CLRT.PlugScatterFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projected Gram and independent triangular factor in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

theorem beta_probability (hk : 2 ≤ k) (hm : 2 ≤ m) : IsProbabilityMeasure (betaLaw k m) := by
  let _ := wishart_probability hk
  let _ := wishart_probability hm
  let _ := wishart_probability (show 2 ≤ k+m by omega)
  have he := congrArg (fun μ : Measure (Mat × Mat) => μ univ) (scatter_factor hk hm)
  rw [Measure.map_apply projectTotal_measurable MeasurableSet.univ,preimage_univ,
    measure_univ,← univ_prod_univ,Measure.prod_prod,measure_univ (μ := wishartLaw (k+m)),mul_one] at he
  exact ⟨he.symm⟩


/-- `sec:pluglik`. The projected Gram and total scatter are independent. -/
theorem gram_scatter (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ((columnsLaw (0 : Fin k → ℝ) 0).prod (columnsLaw (0 : Fin m → ℝ) 0)).map
      (fun p => (gram p, scatter p.1+scatter p.2)) =
        (betaLaw k m).prod (wishartLaw (k+m)) := by
  rw [← scatter_factor hk hm,← scatter_wishart hk,← scatter_wishart hm,
    Measure.map_prod_map _ _ (scatter_measurable k) (scatter_measurable m),
    Measure.map_map projectTotal_measurable
      ((scatter_measurable k).prodMap (scatter_measurable m))]
  rfl

/-- `sec:pluglik`. The three independent orthogonalization coordinates
of the total sample are independent of the projected Gram as a group. -/
theorem gram_joint (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ((columnsLaw (0 : Fin k → ℝ) 0).prod (columnsLaw (0 : Fin m → ℝ) 0)).map
      (fun p => (gram p, factor (scatter p.1+scatter p.2))) =
        (betaLaw k m).prod (bartLaw (k+m)) := by
  let _ := beta_probability hk hm
  let _ := wishart_probability (show 2 ≤ k+m by omega)
  have he : Measurable (fun p : Columns k × Columns m => (gram p,scatter p.1+scatter p.2)) :=
    (gram_measurable k m).prodMk (((scatter_measurable k).comp measurable_fst).add
      ((scatter_measurable m).comp measurable_snd))
  rw [← wishart_factor (show 2 ≤ k+m by omega),← Measure.map_id (μ := betaLaw k m),
    Measure.map_prod_map _ _ measurable_id factor_measurable,← gram_scatter hk hm,
    Measure.map_map (measurable_id.prodMap factor_measurable) he]
  rfl


theorem gram_law (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ((columnsLaw (0 : Fin k → ℝ) 0).prod (columnsLaw (0 : Fin m → ℝ) 0)).map gram =
      betaLaw k m := by
  let _ := wishart_probability (show 2 ≤ k+m by omega)
  have he : Measurable (fun p : Columns k × Columns m => (gram p,scatter p.1+scatter p.2)) :=
    (gram_measurable k m).prodMk (((scatter_measurable k).comp measurable_fst).add
      ((scatter_measurable m).comp measurable_snd))
  have h := congrArg (Measure.map Prod.fst) (gram_scatter hk hm)
  rw [Measure.map_map measurable_fst he,Measure.map_fst_prod,measure_univ,one_smul] at h
  exact h

theorem beta_mem (k m : ℕ) : ∀ᵐ K ∂betaLaw k m, K ∈ domain :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem domain_measurable)

end CLRT.Plug
