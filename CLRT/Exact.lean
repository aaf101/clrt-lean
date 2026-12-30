module

public import CLRT.SectorEstimate

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT

/-- `lem:exact`. The transform of the original positive measure, before
the normalization used in the escape argument. -/
def TzeroMeasure (n : ℕ) (μ : Measure Scale.Quadrant) (c X : ℝ) :=
  ∫ x, (∫ u, (u 0)^2 * Real.cos ((x.2:ℝ) * Real.sqrt c * u 0) *
    Real.exp (Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2) * Real.sqrt X * u 1)
    ∂directions (n+2)) ∂μ

/-- `lem:exact` for arbitrary nonzero positive measures on the closed
quadrant. The exponential moment implies finite mass. -/
theorem exact_nonvanishing (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (μ : Measure Scale.Quadrant) (hμ : μ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hm : (∫⁻ x, ENNReal.ofReal (Real.exp (ε*((x.1:ℝ)^2+(x.2:ℝ)^2))) ∂μ) < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q ∈ Ioo a b, TzeroMeasure n μ (knownCritical n α q) (q + knownCritical n α q) ≠ 0 := by
  have hi : (∫⁻ x, ENNReal.ofReal (Scale.G (2*ε) x) ∂μ) < ⊤ := by
    have h (x : Scale.Quadrant) : Scale.G (2*ε) x =
        Real.exp (ε*((x.1:ℝ)^2+(x.2:ℝ)^2)) := by unfold Scale.G; ring_nf
    simpa only [h] using hm
  have hf : μ univ < ⊤ := by
    apply lt_of_le_of_lt _ hi
    rw [← one_mul (μ univ),← lintegral_const]
    apply lintegral_mono
    intro x
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  have hn := Measure.measure_univ_ne_zero.mpr hμ
  let P : ProbabilityMeasure Scale.Quadrant := ⟨(μ univ)⁻¹ • μ, by
    rw [isProbabilityMeasure_iff,smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn hf.ne⟩
  have ht : (∫⁻ x, ENNReal.ofReal (Scale.G (2*ε) x) ∂(P : Measure Scale.Quadrant)) ≠ ⊤ := by
    change (∫⁻ x, _ ∂(μ univ)⁻¹ • μ) ≠ ⊤
    rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hn) hi.ne
  obtain ⟨q,hq,h⟩ := Sector.exact_for_probabilities n hα P (by positivity : 0 < 2*ε)
    (ENNReal.ofReal_toReal ht).symm.le ha hab
  refine ⟨q,hq,fun hz => h ?_⟩
  change TzeroMeasure n ((μ univ)⁻¹ • μ) _ _ = 0
  rw [TzeroMeasure,integral_smul_measure]
  unfold TzeroMeasure at hz
  rw [hz,smul_zero]

end CLRT
