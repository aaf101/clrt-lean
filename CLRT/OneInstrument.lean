module

public import CLRT.Means
public import CLRT.Likelihood

@[expose] public section
noncomputable section
open MeasureTheory

namespace CLRT.Scalar

/-- `eq:experiment` for k=1. The second parameter is the signed,
whitened first-stage coefficient. The first parameter is still β. -/
def experiment (C : Coordinates) (θ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  law (C.a θ.1 θ.2) (C.b θ.1 θ.2)

instance (C : Coordinates) (θ : ℝ × ℝ) : IsProbabilityMeasure (experiment C θ) := by
  unfold experiment law
  infer_instance

def rule (z : ℝ) : Test (ℝ × ℝ) :=
  ⟨cutoff z, measurable_cutoff z, cutoff_mem z⟩

/-- `thm:main` for one instrument in structural parameters. The null and
the alternative are distinguished by β, also at a zero first stage. -/
theorem admissible_structural (C : Coordinates) (z : ℝ) (hz : 0 ≤ z) :
    Admissible (experiment C) (fun θ => θ.1 = C.β₀) (rule z) := by
  apply admissible_of_power_eq
  intro ψ hw
  obtain ⟨hn, ha⟩ := (weaklyImproves_iff _ _ _ _).mp hw
  have h₀ : ∀ b, power ψ.reject 0 b ≤ power (cutoff z) 0 b := by
    intro b
    obtain ⟨h₁, h₂⟩ := C.null_means b
    have h := hn (C.β₀, b / C.r₂) rfl
    change power ψ.reject (C.a _ _) (C.b _ _) ≤ power (cutoff z) (C.a _ _) (C.b _ _) at h
    rwa [h₁, h₂] at h
  have h₁ : ∀ a b, a ≠ 0 → b ≠ C.slope * a →
      power (cutoff z) a b ≤ power ψ.reject a b := by
    intro a b hx hy
    obtain ⟨β, w, hβ, rfl, rfl⟩ := (C.attainable_iff hx b).mpr hy
    exact ha (β, w) hβ
  intro θ
  exact admissible C.slope z hz ψ.reject ψ.measurable ψ.bounds h₀ h₁
    (C.a θ.1 θ.2) (C.b θ.1 θ.2)

/-- `thm:main`, k=1. The unique positive cutoff of size α for every
structural null produces an admissible test among all randomized rules. -/
theorem calibrated_admissible (C : Coordinates) {α : ℝ} (hα : 0 < α) (h₁ : α < 1) :
    ∃! z : ℝ, 0 < z ∧ Similar (experiment C) (fun θ => θ.1 = C.β₀) α (rule z) ∧
      Admissible (experiment C) (fun θ => θ.1 = C.β₀) (rule z) := by
  obtain ⟨z, ⟨hz, hsize⟩, huniq⟩ := calibration hα h₁
  refine ⟨z, ⟨hz, ?_, admissible_structural C z hz.le⟩, ?_⟩
  · rintro ⟨β, w⟩ (h : β = C.β₀)
    subst β
    change power (cutoff z) (C.a C.β₀ w) (C.b C.β₀ w) = α
    simpa [Coordinates.a] using hsize (C.b C.β₀ w)
  · rintro t ⟨ht, hs, _⟩
    apply huniq
    refine ⟨ht, fun b => ?_⟩
    obtain ⟨h₀, hb⟩ := C.null_means b
    have he := hs (C.β₀, b / C.r₂) rfl
    change power (cutoff t) (C.a _ _) (C.b _ _) = α at he
    rwa [h₀, hb] at he

end CLRT.Scalar
