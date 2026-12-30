module

public import CLRT.Shift
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

theorem affine_jet (L : E →ᴬ[ℝ] G) {s : Set G} {F : G → ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ F s)
    (p : E) (hp : L p ∈ s) (j : ℕ) :
    iteratedFDeriv ℝ j (F ∘ L) p =
      (iteratedFDeriv ℝ j F (L p)).compContinuousLinearMap (fun _ => L.contLinear) := by
  have ht : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have he := ((hf.ftaylorSeriesWithin hs.uniqueDiffOn).comp_continuousAffineMap L
    ).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by simp) ht.uniqueDiffOn (x := p) hp
  rw [← iteratedFDerivWithin_of_isOpen j ht (show p ∈ L ⁻¹' s from hp),← he,
    ← iteratedFDerivWithin_of_isOpen j hs hp]
  rfl

def insertZ (z : Fin k → ℝ) : E →ᴬ[ℝ] (E × (Fin k → ℝ)) where
  toFun p := (p,z)
  linear := LinearMap.inl ℝ _ _
  map_vadd' := by simp
  cont := by fun_prop

theorem continuous_jet {s : Set E} {F : E → (Fin k → ℝ) → ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ))
    (p : E) (hp : p ∈ s) (j : ℕ) :
    Continuous (fun z => iteratedFDeriv ℝ j (fun x => F x z) p) := by
  have ht := hs.prod (isOpen_univ (X := Fin k → ℝ))
  have he (z : Fin k → ℝ) : iteratedFDeriv ℝ j (fun x => F x z) p =
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j =>
        ContinuousLinearMap.inl ℝ E (Fin k → ℝ)))
        (iteratedFDeriv ℝ j F.uncurry (p,z)) :=
    affine_jet (insertZ (E := E) z) ht hf p ⟨hp,mem_univ z⟩ j
  simp_rw [he]
  apply Continuous.comp (ContinuousLinearMap.continuous _)
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  exact ((hf.contDiffAt (ht.mem_nhds ⟨hp,mem_univ z⟩)).continuousAt_iteratedFDeriv
    (k := j) (by simp)).comp (show ContinuousAt (fun y => (p,y)) z by fun_prop)

open Conditional (gaussian)

/-- An envelope for every partial derivative on an open set licenses
differentiation of the Gaussian expectation at every finite order. -/
structure GaussianSmooth (s : Set E) (F : E → (Fin k → ℝ) → ℝ) : Prop where
  domain : IsOpen s
  joint : ContDiffOn ℝ ∞ F.uncurry (s ×ˢ univ)
  bound : ∀ j : ℕ, ∃ B : (Fin k → ℝ) → ℝ, Integrable B (gaussian 0) ∧
    ∀ p ∈ s, ∀ z, ‖iteratedFDeriv ℝ j (fun x => F x z) p‖ ≤ B z

namespace GaussianSmooth
variable {s : Set E} {F : E → (Fin k → ℝ) → ℝ} (h : GaussianSmooth s F)
include h

theorem jet_integrable {p : E} (hp : p ∈ s) (j : ℕ) :
    Integrable (fun z => iteratedFDeriv ℝ j (fun x => F x z) p) (gaussian 0) := by
  obtain ⟨B,hB,hb⟩ := h.bound j
  apply hB.mono' (continuous_jet h.domain h.joint p hp j).aestronglyMeasurable
  exact ae_of_all _ (hb p hp)

theorem integrable {p : E} (hp : p ∈ s) : Integrable (F p) (gaussian 0) := by
  obtain ⟨B,hB,hb⟩ := h.bound 0
  have hc : Continuous (F p) :=
    h.joint.continuousOn.comp_continuous (f := fun z => (p,z)) (by fun_prop)
      (fun z => ⟨hp,mem_univ z⟩)
  apply hB.mono' hc.aestronglyMeasurable
  exact ae_of_all _ (fun z => by simpa using hb p hp z)

theorem smooth_jet :
    HasFTaylorSeriesUpToOn ∞ (fun p => ∫ z, F p z ∂gaussian 0)
      (fun p j => ∫ z, iteratedFDerivWithin ℝ j (fun x => F x z) s p ∂gaussian 0) s := by
  choose B hB hb using h.bound
  have he : HasFTaylorSeriesUpToOn ∞ (fun p => ∫ z, F p z ∂gaussian 0)
      (fun p j => ∫ z, iteratedFDerivWithin ℝ j (fun x => F x z) s p ∂gaussian 0) s := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound
      (p := fun p z => ftaylorSeriesWithin ℝ (fun x => F x z) s p)
      (bound := B) h.domain
    · intro p hp j _
      change AEStronglyMeasurable (fun z => iteratedFDerivWithin ℝ j (fun x => F x z) s p) _
      simp_rw [iteratedFDerivWithin_of_isOpen j h.domain hp]
      exact (h.jet_integrable hp j).aestronglyMeasurable
    · filter_upwards with z p hp j _
      change ‖iteratedFDerivWithin ℝ j (fun x => F x z) s p‖ ≤ _
      rw [iteratedFDerivWithin_of_isOpen j h.domain hp]
      exact hb j p hp z
    · exact fun i _ => hB i
    · filter_upwards with z
      exact (h.joint.comp (f := fun p => (p,z)) (by fun_prop)
        (fun p hp => ⟨hp,mem_univ z⟩)).ftaylorSeriesWithin h.domain.uniqueDiffOn
  exact he

theorem smooth : ContDiffOn ℝ ∞ (fun p => ∫ z, F p z ∂gaussian 0) s :=
  h.smooth_jet.contDiffOn

theorem jet {p : E} (hp : p ∈ s) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => ∫ z, F x z ∂gaussian 0) p =
      ∫ z, iteratedFDeriv ℝ j (fun x => F x z) p ∂gaussian 0 := by
  rw [← iteratedFDerivWithin_of_isOpen j h.domain hp,
    ← h.smooth_jet.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j)
      (by simp) h.domain.uniqueDiffOn hp]
  exact integral_congr_ae (ae_of_all _ fun _ => iteratedFDerivWithin_of_isOpen j h.domain hp)

end GaussianSmooth

end CLRT.Annulus

