module

public import CLRT.Residual

/-!
# Transport of randomized decision rules

A change of sample coordinates separates an informative statistic and a
parameter-free residual. Surjectivity of the parameter map ensures that a
strict risk decrease survives in either direction.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace CLRT.Raw

variable {X Y E Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]

/-- `eq:experiment`. A measurable change of variables and an onto
reparameterization identify the raw law with the reduced law times noise. -/
structure Reduction (P : Θ → Measure X) (Q : Φ → Measure Y) (ν : Measure E)
    (r : Θ → Φ) (e : X ≃ᵐ Y × E) : Prop where
  onto : Function.Surjective r
  law : ∀ θ, (P θ).map e = (Q (r θ)).prod ν

/-- A rule applied to the informative coordinates alone. -/
def lift (e : X ≃ᵐ Y × E) (φ : Test Y) : Test X :=
  ⟨fun x => φ.reject (e x).1,φ.measurable.comp (measurable_fst.comp e.measurable),
    fun _ => φ.bounds _⟩

theorem lift_binary (e : X ≃ᵐ Y × E) {φ : Test Y} (hφ : φ.Binary) :
    (lift e φ).Binary := fun _ => hφ _

/-- The rule in the transformed coordinates before averaging over the residual. -/
def transform (e : X ≃ᵐ Y × E) (ψ : Test X) : Test (Y × E) :=
  ⟨fun y => ψ.reject (e.symm y),ψ.measurable.comp e.symm.measurable,fun _ => ψ.bounds _⟩

/-- Section 2.1. An arbitrary raw-data competitor may require randomization
when expressed in the reduced experiment. -/
def average (e : X ≃ᵐ Y × E) (ν : Measure E) [IsProbabilityMeasure ν] (ψ : Test X) : Test Y :=
  (transform e ψ).average ν

namespace Reduction

variable {P : Θ → Measure X} {Q : Φ → Measure Y} {ν : Measure E}
  {r : Θ → Φ} {e : X ≃ᵐ Y × E} [∀ u, IsProbabilityMeasure (Q u)] [IsProbabilityMeasure ν]

/-- `eq:experiment`. Lifting any reduced rule preserves every power value. -/
theorem power_lift (h : Reduction P Q ν r e) (φ : Test Y) (θ : Θ) :
    power P (lift e φ) θ = power Q φ (r θ) := by
  have he : MeasurePreserving e (P θ) ((Q (r θ)).prod ν) := ⟨e.measurable,h.law θ⟩
  exact (he.integral_comp' (φ.lift E).reject).trans (CLRT.power_lift Q ν φ (r θ))

/-- `eq:experiment`. Integrating out the noise preserves every power value. -/
theorem power_average (h : Reduction P Q ν r e) (ψ : Test X) (θ : Θ) :
    power Q (average e ν ψ) (r θ) = power P ψ θ := by
  have he : MeasurePreserving e (P θ) ((Q (r θ)).prod ν) := ⟨e.measurable,h.law θ⟩
  exact (CLRT.power_average Q ν (transform e ψ) (r θ)).trans (he.symm e |>.integral_comp' ψ.reject)


theorem risk_lift (h : Reduction P Q ν r e) (H : Φ → Prop) (φ : Test Y) (θ : Θ) :
    risk P (fun t => H (r t)) (lift e φ) θ = risk Q H φ (r θ) := by
  unfold risk
  rw [h.power_lift]

theorem risk_average (h : Reduction P Q ν r e) (H : Φ → Prop) (ψ : Test X) (θ : Θ) :
    risk Q H (average e ν ψ) (r θ) = risk P (fun t => H (r t)) ψ θ := by
  unfold risk
  rw [h.power_average]

/-- `thm:main`. A dominating rule in the reduced coordinates dominates
the lifted benchmark for all raw parameters, including the unidentified case. -/
theorem dominates (h : Reduction P Q ν r e) {H : Φ → Prop} {ψ φ : Test Y}
    (hd : Dominates Q H ψ φ) :
    Dominates P (fun θ => H (r θ)) (lift e ψ) (lift e φ) := by
  obtain ⟨hw,u,hs⟩ := hd
  obtain ⟨θ,rfl⟩ := h.onto u
  refine ⟨fun t => ?_,θ,?_⟩
  · rw [h.risk_lift,h.risk_lift]
    exact hw _
  · rw [h.risk_lift,h.risk_lift]
    exact hs

/-- `thm:main`. Admissibility is equivalent in both experiments when
the competing class consists of all measurable randomized tests. -/
theorem admissible_iff (h : Reduction P Q ν r e) (H : Φ → Prop) (φ : Test Y) :
    Admissible P (fun θ => H (r θ)) (lift e φ) ↔ Admissible Q H φ := by
  constructor
  · rintro ha ⟨ψ,hd⟩
    exact ha ⟨lift e ψ,h.dominates hd⟩
  · rintro ha ⟨ψ,hw,θ,hs⟩
    apply ha
    refine ⟨average e ν ψ,?_,r θ,?_⟩
    · intro u
      obtain ⟨t,rfl⟩ := h.onto u
      rw [h.risk_average,← h.risk_lift]
      exact hw t
    · rw [h.risk_average,← h.risk_lift]
      exact hs

/-- Section 2.1. Joint rejection probabilities agree on every event in the
retained coordinates. In particular this holds for every event in T alone,
the defining integral identity for preservation of conditional power. -/
theorem rejection_on (h : Reduction P Q ν r e) (ψ : Test X) (θ : Θ)
    (S : Set Y) (hS : MeasurableSet S) :
    (∫ x, ((Prod.fst ∘ e) ⁻¹' S).indicator ψ.reject x ∂P θ) =
      ∫ y, S.indicator (average e ν ψ).reject y ∂Q (r θ) := by
  have he : MeasurePreserving e (P θ) ((Q (r θ)).prod ν) := ⟨e.measurable,h.law θ⟩
  let f := (Prod.fst ⁻¹' S).indicator (transform e ψ).reject
  have hf : Integrable f ((Q (r θ)).prod ν) :=
    ((transform e ψ).integrable _).indicator (measurable_fst hS)
  refine Eq.trans ?_ ((he.integral_comp' f).trans ((integral_prod f hf).trans ?_))
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : (e x).1 ∈ S <;> simp [f,transform,Set.indicator,hx]
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ S <;> simp [f,average,Test.average,Set.indicator,hy]

end Reduction

end CLRT.Raw
