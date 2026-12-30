module

public import CLRT.OneInstrument
public import CLRT.Residual
public import CLRT.Geometry
public import CLRT.Boundary

@[expose] public section
noncomputable section
open MeasureTheory

namespace CLRT

/-- `eq:boundary`. From the maximized likelihood to the ellipse for q > 0. -/
theorem lr_acceptance_iff (x q z c : ℝ) (hq : 0 < q) (hc : 0 < c) :
    lrStatistic x q z ≤ c ↔ (z ^ 2 / q) / c + (x - z ^ 2 / q) / (q + c) ≤ 1 :=
  (lr_le_iff x q z c hc).trans (acceptance_iff x q z c _ _ hq hc rfl rfl)

/-- `thm:main`, k=1, in the independent coordinates of `eq:experiment`.
An arbitrary fixed residual law can be retained. The decision agrees
pointwise with the likelihood comparison, including T=0. -/
theorem one_instrument {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (C : Coordinates) {α : ℝ} (hα : 0 < α) (h₁ : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ φ : Test ((ℝ × ℝ) × E),
      (∀ s t e, φ.reject ((s, t), e) =
        if c < lrStatistic (s ^ 2) (t ^ 2) (s * t) then 1 else 0) ∧
      Similar (fun θ => (Scalar.experiment C θ).prod ν) (fun θ => θ.1 = C.β₀) α φ ∧
      Admissible (fun θ => (Scalar.experiment C θ).prod ν) (fun θ => θ.1 = C.β₀) φ := by
  obtain ⟨z, ⟨hz, hs, ha⟩, _⟩ := Scalar.calibrated_admissible C hα h₁
  refine ⟨z ^ 2, sq_pos_of_pos hz, (Scalar.rule z).lift E, ?_, ?_,
    (admissible_prod_iff _ ν _ _).mpr ha⟩
  · intro s t e
    have h : lrStatistic (s ^ 2) (t ^ 2) (s * t) ≤ z ^ 2 ↔ |s| ≤ z :=
      (lr_le_iff _ _ _ _ (sq_pos_of_pos hz)).trans (Scalar.scalar_boundary s t z hz)
    simp only [Test.lift, Scalar.rule, Scalar.cutoff, show z ^ 2 < lrStatistic (s ^ 2) (t ^ 2) (s * t) ↔ z < |s| by
      simpa only [not_le] using not_congr h]
  · intro θ hθ
    rw [power_lift]
    exact hs θ hθ

end CLRT
