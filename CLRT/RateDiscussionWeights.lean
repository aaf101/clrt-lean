module
public import CLRT.TheoremTwo
public import CLRT.Infinity
import all CLRT.WeightedPower
import Mathlib.Tactic.Linarith

/-! Arbitrary weights on a signal sphere following `thm:log`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Rates
open FirstOrder
variable {k n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}

/-- The ratio in the comparison following `eq:uniformsharp`. -/
def normalizedGain (W : Measure (Signal k)) (ψ φ : Test (Columns k)) : ℝ :=
  (wap W signalLaw ψ - wap W signalLaw φ) / (∫ θ, θ.1^2 ∂W)

private theorem integrate_sphere (W : Measure (Signal k)) [IsProbabilityMeasure W]
    {R : ℝ} (hs : ∀ᵐ θ ∂W, θ.1^2+θ.2.1^2 = R^2) (hm : 0 < ∫ θ, θ.1^2 ∂W)
    (ψ φ : Test (Columns k)) {l u : ℝ}
    (hg : ∀ θ : Signal k, θ.1^2+θ.2.1^2 = R^2 →
      gain (signalLaw θ) ψ φ ∈ Icc (θ.1^2*l) (θ.1^2*u)) :
    normalizedGain W ψ φ ∈ Icc l u := by
  have hi : Integrable (fun θ => θ.1^2) W := by
    refine (integrable_const (R^2)).mono' (measurable_fst.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hs] with θ h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg θ.2.1)).trans h.le
  have hp (τ : Test (Columns k)) := intPower W signalLaw τ
    (signalPower_measurable _).aestronglyMeasurable
  rw [normalizedGain,wap,wap,mem_Icc,le_div_iff₀' hm,div_le_iff₀' hm,
    ← integral_mul_const,← integral_mul_const,← integral_sub (hp ψ) (hp φ)]
  exact ⟨integral_mono_ae (hi.mul_const l) ((hp ψ).sub (hp φ))
    (hs.mono fun θ h => (hg θ h).1),integral_mono_ae ((hp ψ).sub (hp φ)) (hi.mul_const u)
    (hs.mono fun θ h => (hg θ h).2)⟩


open ProbabilityTheory

/-- The average-power statement after `eq:uniformsharp`. Both the rule and
the radius threshold are chosen before the weights, which may concentrate
arbitrarily close to a null mean. -/
theorem weighted_sphere (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      feasible C n hα (asTest ψ (n+2)) ∧ invariant (asTest ψ (n+2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ W : Measure (Signal (n+2)),
        IsProbabilityMeasure W → (∀ᵐ θ ∂W, θ.1^2+θ.2.1^2 = R^2) → (0 < ∫ θ, θ.1^2 ∂W) →
        let φ := (clrtLevel n hα).1
        let g := normalizedGain W (asTest ψ (n+2)) φ
        let G := sSup {y | ∃ τ, feasible C n hα τ ∧ y = normalizedGain W τ φ}
        Real.exp (-(1/4+ε)*R^2) ≤ g ∧ g ≤ G ∧ G ≤ Real.exp (-(1/4-ε)*R^2) := by
  obtain ⟨_,_,_,_,hu,ψ,δ,hi,hf,hin,_,hl,_⟩ := Upper.theorem_two C n hα ht
    (gaussianPDFReal_nonneg 0 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  refine ⟨ψ,δ,hi,hf C,hin,fun ε he => ?_⟩
  filter_upwards [hl ε he,hu ε he] with R h₁ h₂ W hw hs hm
  intro φ g G
  let S := {y | ∃ τ, feasible C n hα τ ∧ y = normalizedGain W τ φ}
  have hmem : g ∈ S := ⟨_,hf C,rfl⟩
  have hbound : Real.exp (-(1/4-ε)*R^2) ∈ upperBounds S := by
    rintro _ ⟨τ,htau,rfl⟩
    apply (integrate_sphere W hs hm τ φ (l := 0) ?_).2
    intro θ hθ
    rcases θ with ⟨a,b,u,hu⟩
    change gain (columnsLaw (a • u) (b • u)) τ (clrtLevel n hα).1 ∈ Icc (a^2*0) (a^2*_ )
    rw [mul_zero]
    refine ⟨feasible_nonneg htau _ _ _ hu,?_⟩
    by_cases ha : a = 0
    · rw [ha,zero_smul,feasible_null htau]
      simp
    exact h₂ τ htau a b u hu ha hθ
  refine ⟨?_,le_csSup ⟨_,hbound⟩ hmem,csSup_le ⟨_,hmem⟩ hbound⟩
  apply (integrate_sphere W hs hm (asTest ψ (n+2)) φ (u := Real.exp (-(1/4-ε)*R^2)) ?_).1
  rintro ⟨a,b,u,hu⟩ hθ
  change gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1 ∈
    Icc (a^2*_) (a^2*_)
  by_cases ha : a = 0
  · rw [ha,zero_smul,feasible_null (hf C)]
    simp
  exact ⟨h₁ a b u hu ha hθ,h₂ _ (hf C) a b u hu ha hθ⟩

end CLRT.Rates
