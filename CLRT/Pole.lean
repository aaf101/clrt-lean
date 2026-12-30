module

public import CLRT.PoleLimitSum
public import CLRT.PoleSegment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.Scale

/-- Appendix E, `eq:pole-derivative`. The uniform bounds and the
limit hold on the same sequence whenever the chosen scale is one. -/
theorem pole_step (n : ℕ) {α ξ c τ M : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hM : 0 < M) : PoleStep n hα ξ c τ M := by
  intro μ A f hv ht hm hf
  exact ⟨hv.pole_estimates hc he hτ hM ht hm,Complex.slitPlane,Complex.isOpen_slitPlane,
    Complex.ofReal_mem_slitPlane.mpr hc,Subset.rfl,
    pole_kernel_limit n hτ hM hv.growth (Eventually.of_forall hv.scale) hm hf⟩

end CLRT.Scale
