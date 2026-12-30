module

public import CLRT.AngularMixture

/-! Exponential moments with the small-angle variable t = √v in `sec:logproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture
open FirstOrder

variable {k : ℕ}

def angularDensity (ψ φ : Test (Columns k)) (c : ℝ) (p : (Fin k → ℝ) × ℝ) : ℝ :=
  signedGain ψ φ p.1 (p.2^2) * Real.exp (c * colSq p.1)

def angularMeasure (k : ℕ) (v₀ : ℝ) : Measure ((Fin k → ℝ) × ℝ) :=
  volume.prod (volume.restrict (Ioo 0 (Real.sqrt v₀)))

/-- Small-angle moment in `sec:logproof`, with a uniform bound over competitors. -/
def AngularMoment (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ v₀ ∈ Ioo (0:ℝ) (1/2), ∀ c ∈ Ioo (0:ℝ) (1/4), ∃ B : ℝ, 0 < B ∧
    ∀ ψ, Rates.feasible C n hα ψ →
      let f := angularDensity ψ (clrtLevel n hα).1 c
      Integrable f (angularMeasure (n+2) v₀) ∧
        (∫ V, ∫ t in Ioo 0 (Real.sqrt v₀), f (V,t)) ≤ B

/-- The corresponding integrability statement for each competitor in `sec:logproof`. -/
def AngularIntegrable (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ v₀ ∈ Ioo (0:ℝ) (1/2), ∀ c ∈ Ioo (0:ℝ) (1/4), ∀ ψ, Rates.feasible C n hα ψ →
    Integrable (angularDensity ψ (clrtLevel n hα).1 c) (angularMeasure (n+2) v₀)

theorem signedGain_continuous (ψ φ : Test (Columns k)) :
    Continuous (fun p : (Fin k → ℝ) × ℝ => signedGain ψ φ p.1 p.2) := by
  let f := fun (p : Columns k) => Rates.gain (columnsLaw p.1 p.2) ψ φ
  have h : Continuous f := (continuous_power ψ).sub (continuous_power φ)
  exact ((h.comp (show Continuous (fun p : (Fin k → ℝ) × ℝ =>
    (Real.sqrt p.2 • p.1, Real.sqrt (1-p.2) • p.1)) by fun_prop)).add
    (h.comp (show Continuous (fun p : (Fin k → ℝ) × ℝ =>
    ((-Real.sqrt p.2) • p.1, Real.sqrt (1-p.2) • p.1)) by fun_prop))).div_const _

theorem angularDensity_continuous (ψ φ : Test (Columns k)) (c : ℝ) :
    Continuous (angularDensity ψ φ c) := by
  have hs := (signedGain_continuous ψ φ).comp
    (show Continuous (fun p : (Fin k → ℝ) × ℝ => (p.1,p.2^2)) by fun_prop)
  exact hs.mul (show Continuous (fun p : (Fin k → ℝ) × ℝ =>
    Real.exp (c * colSq p.1)) by unfold colSq; fun_prop)

theorem angularDensity_nonneg {C : Coordinates} {n : ℕ} {α : ℝ}
    {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test (Columns (n+2))} (hw : Rates.feasible C n hα ψ)
    (c : ℝ) (p : (Fin (n+2) → ℝ) × ℝ) :
    0 ≤ angularDensity ψ (clrtLevel n hα).1 c p :=
  mul_nonneg (signedGain_nonneg hw _ _) (Real.exp_pos _).le

end CLRT.AngularMixture
