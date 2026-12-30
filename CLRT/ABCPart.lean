module

public import CLRT.Singularity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A summand of the continuation argument in `sec:logproof`

The gain divided by the angle and the absolute test change in the
conditional loss are fixed positive weights. Move these factors into
the measure only on the retained set, where the normalized kernel
has positive amplitude.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Singularity
namespace CLRT.ABC

/-- One full integral and its representation on the retained region. -/
structure Part (X : Type) [MeasurableSpace X] where
  μ : Measure X
  F : X → ℂ → ℂ
  W : X → ℝ
  keep : Set X
  T : X → Term
  measurable : MeasurableSet keep
  weight : Measurable W
  positive : ∀ p ∈ keep, 0 ≤ W p
  formula : ∀ p ∈ keep, ∀ z : ℂ, F p z = W p * (T p).kernel z

namespace Part
variable {X : Type} [MeasurableSpace X] (A : Part X)

def weighted : Measure A.keep :=
  (A.μ.comap Subtype.val).withDensity (fun p : A.keep => ENNReal.ofReal (A.W p))

def retained (p : A.keep) : Term := A.T p

def discarded (z : ℂ) := ∫ p in A.keepᶜ, A.F p z ∂A.μ

private theorem change (z : ℂ) :
    (fun p : A.keep => (ENNReal.ofReal (A.W p)).toReal • (A.retained p).kernel z) =
      (fun p => A.F p z) ∘ Subtype.val := by
  funext p
  rw [Function.comp_apply,A.formula _ p.property,ENNReal.toReal_ofReal (A.positive _ p.property),
    Complex.real_smul]
  rfl

theorem retained_iff (z : ℂ) :
    Integrable (fun p => (A.retained p).kernel z) A.weighted ↔
    IntegrableOn (fun p => A.F p z) A.keep A.μ := by
  have hm : Measurable (fun p : A.keep => A.W p) := A.weight.comp (by fun_prop : Measurable (Subtype.val : A.keep → X))
  rw [weighted,integrable_withDensity_iff_integrable_smul'
    hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    A.change z,integrableOn_iff_comap_subtypeVal A.measurable]

theorem split {z : ℂ} (hi : Integrable (fun p => A.F p z) A.μ) :
    (∫ p, (A.retained p).kernel z ∂A.weighted) + A.discarded z = ∫ p, A.F p z ∂A.μ := by
  have hm : Measurable (fun p : A.keep => A.W p) :=
    A.weight.comp (by fun_prop : Measurable (Subtype.val : A.keep → X))
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),A.change z]
  change (∫ p : A.keep, A.F p z ∂A.μ.comap Subtype.val) + _ = _
  rw [integral_subtype_comap A.measurable (fun p => A.F p z)]
  exact integral_add_compl A.measurable hi

/-- Conditional on integrability to the left, the omitted part
extends to a neighborhood of the real center. -/
def Tails (x : ℝ) : Prop :=
  (∀ᶠ t : ℝ in nhdsWithin x (Iio x), Integrable (fun p => A.F p t) A.μ) →
    AnalyticAt ℂ A.discarded (x:ℂ) ∧
    ∀ᶠ t : ℝ in nhds x, IntegrableOn (fun p => A.F p t) A.keepᶜ A.μ

theorem join {z : ℂ} (hi : Integrable (fun p => (A.retained p).kernel z) A.weighted)
    (hd : IntegrableOn (fun p => A.F p z) A.keepᶜ A.μ) : Integrable (fun p => A.F p z) A.μ := by
  have hh := integrableOn_union.mpr ⟨(A.retained_iff z).mp hi,hd⟩
  rwa [union_compl_self,integrableOn_univ] at hh

end Part
end CLRT.ABC
