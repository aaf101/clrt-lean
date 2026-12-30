module

public import CLRT.Main
public import CLRT.Raw
public import CLRT.Sampling
public import CLRT.Design
public import CLRT.WhiteningSigns

/-!
# Theorem 1 on the full sample

The recorded observation consists of both columns of Y. Its law is a
shift of the product of bivariate Gaussian row laws with covariance Ω.
The test uses the displayed matrix statistic from Section 2.1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
namespace CLRT.Raw

variable {k l N : ℕ}

/-- The statistics in `eq:experiment`, before dropping the residual rows. -/
def statistics (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ) (Y : Columns N) : Columns k :=
  let W := B C N Y
  ((designRoot Z)⁻¹ *ᵥ (Zᵀ *ᵥ W.1), (designRoot Z)⁻¹ *ᵥ (Zᵀ *ᵥ W.2))

theorem statistics_measurable (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ) :
    Measurable (statistics C Z) := by
  let P := (designRoot Z)⁻¹ * Zᵀ
  have hm : Measurable (P.mulVec) := P.mulVecLin.continuous_of_finiteDimensional.measurable
  unfold statistics
  simp only [mulVec_mulVec]
  exact (hm.comp (measurable_fst.comp (B C N).measurable)).prodMk
    (hm.comp (measurable_snd.comp (B C N).measurable))

def onSample (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ) (φ : Test Data) :
    Test (Columns N) :=
  ⟨(asTest φ k).reject ∘ statistics C Z,
    (asTest φ k).measurable.comp (statistics_measurable C Z),fun _ => (asTest φ k).bounds _⟩

private theorem onSample_eq (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec) (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
    (hh : ∀ x, rotate H (Z *ᵥ x) = Fin.append (designEquiv Z hz x) 0) (φ : Test Data) :
    onSample C Z φ = lift (observe C H) (asTest φ k) := by
  have he : statistics C Z = fun Y => (observe C H Y).1 := by
    funext Y
    rw [observe_fst C H Y,row_statistic hz hh,row_statistic hz hh]
    rfl
  unfold onSample
  simp only [he]
  rfl


/-- `thm:main` on Y, with no restriction on the competing measurable
randomized tests and no assumption of prior residual reduction.
The number of observations is k + l with k = n + 1. -/
theorem classification_on_sample (n l : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (Ω : Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec) :
    (¬ Admissible (samplingLaw Ω Z) (fun p => p.1 = C.β₀)
      (onSample C Z (levelRule hα n))) ↔ 2 ≤ n+1 := by
  obtain ⟨H,hH⟩ := row_rotation Z hz
  rw [samplingLaw_eq Ω hΩ C hc Z,onSample_eq C Z hz H hH]
  exact classification lemma_one n hα C Z (designEquiv Z hz) H hH

/-- `thm:main`. Every positive definite covariance and hypothesized
coefficient admit a whitening frame with the stated classification. -/
theorem theorem_one (n l : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (Ω : Cov) (hΩ : Ω.PosDef) (β₀ : ℝ)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 ∧
      ((¬ Admissible (samplingLaw Ω Z) (fun p => p.1 = β₀)
        (onSample C Z (levelRule hα n))) ↔ 2 ≤ n+1) := by
  obtain ⟨C,hβ,hc⟩ := whitening Ω hΩ β₀
  exact ⟨C,hβ,hc,by rw [← hβ]; exact classification_on_sample n l hα Ω hΩ C hc Z hz⟩


/-- `eq:size` and `eq:gain` from `thm:main`, with signal length measured
in the actual design. The one test on the reduced data precedes all
choices of design, covariance, coefficient, and first stage. -/
theorem improvement_on_sample (n : ℕ) {α ξ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
    ∀ (l : ℕ) (Ω : Cov), Ω.PosDef → ∀ C : Coordinates,
      (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 →
      ∀ Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ, Function.Injective Z.mulVec →
      let P := samplingLaw Ω Z
      let χ := onSample C Z ψ
      let φ := onSample C Z (knownRule n hα)
      χ.Binary ∧ Dominates P (fun p => p.1 = C.β₀) χ φ ∧
      (∀ Y, let p := statistics C Z Y
            gramMinus (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ ξ →
              χ.reject Y = φ.reject Y) ∧
      (∀ π (D : Set (Fin (n+2) → ℝ)), MeasurableSet D →
        let E := (fun Y => (statistics C Z Y).2) ⁻¹' D
        (∫ Y in E, χ.reject Y ∂P (C.β₀,π)) = (P (C.β₀,π)).real E * α) ∧
      (∀ β π, β ≠ C.β₀ → π ≠ 0 →
        let r := strength (designRoot Z *ᵥ π)
        gainFloor δ (C.a β r) (C.b β r) ≤ power P χ (β,π) - power P φ (β,π)) := by
  obtain ⟨ψ,δ,hi,hh⟩ := common_improvement lemma_one n hα ξ hξ
  refine ⟨ψ,δ,hi,?_⟩
  intro l Ω hΩ C hc Z hz
  obtain ⟨H,hH⟩ := row_rotation Z hz
  have h := hh C Z (designEquiv Z hz) H hH
  have ht : statistics C Z = fun Y => (observe C H Y).1 := by
    funext Y
    rw [observe_fst C H Y,row_statistic hz hH,row_statistic hz hH]
    rfl
  rw [samplingLaw_eq Ω hΩ C hc Z,onSample_eq C Z hz H hH,onSample_eq C Z hz H hH,ht]
  exact ⟨h.binary,h.dominates,h.agree,h.size,h.gain⟩

end CLRT.Raw
