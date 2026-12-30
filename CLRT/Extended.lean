module

public import CLRT.ExtendedPrior
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology

namespace CLRT.Extended
open Conditional (gaussian)
variable {n k : ℕ} {α ε : ℝ}


/-- The same extended comparison on the signal parameterization of
`cor:infinity`. A single identified alternative at any fixed false
coefficient suffices. -/
theorem extended_signal (C : Coordinates) (j : Fin k) (α : ℝ)
    {β : ℝ} (hβ : β ≠ C.β₀) (hε : 0 < ε) :
    ∃ θ : Signal k, θ.1 ≠ 0 ∧ (∃ v ≠ (0 : Fin k → ℝ),
      signalLaw θ = structuralLaw C k (β,v)) ∧
      ∀ ψ : SimilarTest C k α,
        (⨆ φ : SimilarTest C k α, wap (Measure.dirac θ) signalLaw φ.1) <
          wap (Measure.dirac θ) signalLaw ψ.1 + ε := by
  let _ : Nonempty (Fin k) := ⟨j⟩
  obtain ⟨v,hv,h⟩ := ((show ∀ᶠ v in 𝓝[≠] (0:Fin k → ℝ), v ≠ 0 from self_mem_nhdsWithin).and
    ((uniform_similar C k β α (show 0 < ε/3 by positivity)).filter_mono
      nhdsWithin_le_nhds)).exists
  have h₀ : strength v ≠ 0 := mt (strength_zero_iff v).mp hv
  let θ : Signal k := (C.a β (strength v),C.b β (strength v),⟨direction v,direction_unit hv⟩)
  have he : signalLaw θ = structuralLaw C k (β,v) := by
    have hr : strength v • direction v = v := smul_inv_smul₀ h₀ v
    simp only [θ,signalLaw,structuralLaw,Coordinates.a,Coordinates.b,mul_assoc,
      mul_comm (strength v),mul_smul,hr]
  have hw (ψ : SimilarTest C k α) :
      |wap (Measure.dirac θ) signalLaw ψ.1 - α| < ε/3 := by
    rw [wap,integral_dirac,power,he]
    exact h ψ.1 ψ.2
  refine ⟨θ,?_,⟨v,hv,he⟩,?_⟩
  · exact mul_ne_zero (mul_ne_zero h₀ C.hr₁) (sub_ne_zero.mpr hβ)
  · intro ψ
    have : Nonempty (SimilarTest C k α) := ⟨ψ⟩
    refine lt_of_le_of_lt (b := α + ε/3) (ciSup_le fun φ => ?_) ?_
    · linarith [(abs_lt.mp (hw φ)).2]
    · linarith [(abs_lt.mp (hw ψ)).1]

end CLRT.Extended

