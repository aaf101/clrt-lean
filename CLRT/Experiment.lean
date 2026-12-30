module

public import CLRT.Statistic
public import CLRT.Conditional

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT
open Conditional (gaussian gaussian_ac)

variable {k : ℕ}

/-- `eq:experiment`. The observations are independent Gaussian columns,
indexed by actual means rather than by a parameterization of a unit vector. -/
def columnsLaw (s t : Fin k → ℝ) : Measure (Columns k) := (gaussian s).prod (gaussian t)

instance (s t : Fin k → ℝ) : IsProbabilityMeasure (columnsLaw s t) := by
  unfold columnsLaw
  infer_instance

/-- The central experiment in `sec:dual`, pushed to the three statistics. -/
def centralData (k : ℕ) : Measure Data :=
  (columnsLaw (k := k) 0 0).map statistic

instance (k : ℕ) : IsProbabilityMeasure (centralData k) :=
  (Measure.isProbabilityMeasure_map_iff statistic_measurable.aemeasurable).mpr inferInstance

def conditionalRejection (τ : Test (Columns k)) (t : Fin k → ℝ) : ℝ :=
  ∫ s, τ.reject (s, t) ∂gaussian 0

/-- `eq:size`. Under the product law this is conditional size given T,
for every possible mean of T. -/
def CondSimilar (α : ℝ) (τ : Test (Columns k)) : Prop :=
  ∀ m : Fin k → ℝ, ∀ᵐ t ∂gaussian m, conditionalRejection τ t = α

theorem condSimilar_null {α : ℝ} {τ : Test (Columns k)} (hs : CondSimilar α τ)
    (m : Fin k → ℝ) : (∫ p, τ.reject p ∂columnsLaw 0 m) = α := by
  unfold columnsLaw
  rw [integral_prod_symm _ (τ.integrable _)]
  change (∫ t, conditionalRejection τ t ∂gaussian m) = α
  rw [integral_congr_ae (show conditionalRejection τ =ᵐ[gaussian m] fun _ => α from hs m)]
  simp

private theorem conditional_moment {α : ℝ} {φ : Data → ℝ} {D : Set Data}
    (ψ : Test Data) (h : ψ.reject ∈ calibratedTests (centralData k) coordQ α D φ)
    (u : Set ℝ) (hu : MeasurableSet u) :
    (∫ t in colSq ⁻¹' u, conditionalRejection (asTest ψ k) t ∂gaussian 0) =
      ∫ _ in colSq ⁻¹' u, α ∂gaussian (0 : Fin k → ℝ) := by
  have hm : Measurable (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have hq := coordQ_measurable hu
  have hs : (∫ p in coordQ ⁻¹' u, ψ.reject p ∂centralData k) =
      ∫ _ in coordQ ⁻¹' u, α ∂centralData k := by
    rw [h.2.2.2 u hu, setIntegral_const, smul_eq_mul, mul_comm]
  unfold centralData at hs
  rw [setIntegral_map hq ψ.measurable.aestronglyMeasurable statistic_measurable.aemeasurable,
    setIntegral_map hq aestronglyMeasurable_const statistic_measurable.aemeasurable] at hs
  have he (τ : Test (Columns k)) :
      (∫ p in statistic ⁻¹' (coordQ ⁻¹' u), τ.reject p ∂columnsLaw 0 0) =
        ∫ t in colSq ⁻¹' u, conditionalRejection τ t ∂gaussian 0 := by
    rw [← integral_indicator (statistic_measurable hq), ← integral_indicator (hm hu)]
    unfold columnsLaw
    rw [integral_prod_symm _ ((τ.integrable _).indicator (statistic_measurable hq))]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : colSq t ∈ u <;> simp [indicator, statistic, coordQ, ht, conditionalRejection]
  rw [← he (asTest ψ k)]
  refine hs.trans ?_
  have hu' : statistic ⁻¹' (coordQ ⁻¹' u) =
      (univ : Set (Fin k → ℝ)) ×ˢ (colSq ⁻¹' u) := by
    ext x
    simp [statistic, coordQ]
  rw [hu', setIntegral_const, setIntegral_const]
  simp [measureReal_def, columnsLaw, Measure.prod_prod]

/-- `sec:dual`. Once the conditional law depends only on q, the central q
moments imply conditional size given the full T at every null mean. -/
theorem conditional_size_of_q_moments {α : ℝ} {φ : Data → ℝ} {D : Set Data}
    (ψ : Test Data) (h : ψ.reject ∈ calibratedTests (centralData k) coordQ α D φ)
    (hrad : ∃ f : ℝ → ℝ, Measurable f ∧
      ∀ t : Fin k → ℝ, conditionalRejection (asTest ψ k) t = f (colSq t)) :
    CondSimilar α (asTest ψ k) := by
  obtain ⟨f, hf, he⟩ := hrad
  let γ := gaussian (0 : Fin k → ℝ)
  have hm : Measurable (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have : IsProbabilityMeasure (γ.map colSq) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable f (γ.map colSq) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
    have hg : (f ∘ colSq) = conditionalRejection (asTest ψ k) := funext fun t => (he t).symm
    rw [hg]
    exact ((asTest ψ k).integrable (γ.prod γ)).integral_prod_right
  have ha : f =ᵐ[γ.map colSq] fun _ => α := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hi.integrableOn) (fun _ _ _ => (integrable_const _).integrableOn) ?_
    intro u hu _
    rw [setIntegral_map hu hf.aestronglyMeasurable hm.aemeasurable,
      setIntegral_map hu aestronglyMeasurable_const hm.aemeasurable]
    simpa only [he] using conditional_moment ψ h u hu
  intro m
  have hq : ∀ᵐ t ∂γ, f (colSq t) = α := ae_of_ae_map hm.aemeasurable ha
  filter_upwards [(gaussian_ac m 0).ae_le hq] with t ht
  exact (he t).trans ht

end CLRT
