module

public import CLRT.CriticalBoundaryAmplitude

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra.CriticalBranch

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {ν ε d v : ℝ}

/-- Uniform first-order control at the zero-angle endpoint in `eq:ABC`. -/
theorem A_lipschitz (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ V, ∀ ξ ∈ Icc (0:ℝ) d, ∀ x ∈ Icc (0:ℝ) v,
      ‖A s w z ξ x‖ ≤ K ∧ ‖A s w z ξ x - A s w z ξ 0‖ ≤ K*x := by
  obtain ⟨K,hK,hb⟩ := h.A_bound hw hv he
  refine ⟨K,hK,fun z hz ξ hξ x hx => ⟨(hb z hz ξ hξ x hx).1,?_⟩⟩
  simpa only [sub_zero,Real.norm_of_nonneg hx.1] using
    Convex.norm_image_sub_le_of_norm_deriv_le (f := A s w z ξ)
      (fun y hy => (hb z hz ξ hξ y hy).2.1)
      (fun y hy => (hb z hz ξ hξ y hy).2.2) (convex_Icc 0 v) (left_mem_Icc.mpr hv.le) hx

end CLRT.Volterra.CriticalBranch
