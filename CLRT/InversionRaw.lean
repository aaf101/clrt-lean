module

public import CLRT.InversionMain
public import CLRT.Raw
public import CLRT.Design

/-!
# Confidence sets on the original observations

Whiten once and project the observed matrix on the design. The fixed
matrix statistic is independent of the candidate coefficient, so the
whole acceptance relation pulls back by a single measurable map.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped ENNReal

namespace CLRT.Inversion
open Raw

variable {k l : ℕ}

/-- `sec:setproof`. The statistic (Z'Z)^(-1/2) Z' Y B in the fixed
whitening frame C, before rotation to each candidate line. -/
def standardized (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (Y : Columns (k+l)) : Columns k :=
  ((designRoot Z)⁻¹ *ᵥ (Zᵀ *ᵥ (B C (k+l) Y).1),
   (designRoot Z)⁻¹ *ᵥ (Zᵀ *ᵥ (B C (k+l) Y).2))

/-- `cor:inversion`. At the full-rank design the first-stage coordinate
is (Z'Z)^(1/2) π. No part of this reduction depends on the candidate. -/
theorem standardized_law (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec) (β : ℝ) (p : Fin k → ℝ) :
    MeasurePreserving (standardized C Z) (rawLaw C Z (β,p))
      (structuralLaw C k (β,designEquiv Z hz p)) := by
  obtain ⟨H,hH⟩ := row_rotation Z hz
  have he : standardized C Z = Prod.fst ∘ observe C H := by
    funext Y
    rw [Function.comp_apply, observe_fst,row_statistic hz hH,row_statistic hz hH]
    rfl
  rw [he]
  exact measurePreserving_fst.comp
    ⟨(observe C H).measurable,rawLaw_observe C Z (designEquiv Z hz) H hH (β,p)⟩

/-- `cor:inversion`. Joint acceptance in the observed data and candidate.
In particular the same projection is used over the entire coefficient line. -/
def rawConfidence (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ) (φ : Test Data) :
    Set (Columns (k+l) × ℝ) :=
  (fun z => (standardized C Z z.1,z.2)) ⁻¹' confidence φ (coefficient C)

variable (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec)

include hz in
theorem measurable_rawConfidence (φ : Test Data) : MeasurableSet (rawConfidence C Z φ) :=
  (((standardized_law C Z hz 0 0).measurable.comp measurable_fst).prodMk measurable_snd)
    (measurable_confidence φ (coefficient_continuous C))

include hz in
theorem raw_inclusion (φ : Test Data) (β : ℝ) (p : Fin k → ℝ) (t : ℝ) :
    inclusion (rawLaw C Z (β,p)) (rawConfidence C Z φ) t =
    inclusion (structuralLaw C k (β,designEquiv Z hz p)) (confidence φ (coefficient C)) t := by
  have h : MeasurableSet (accepted (confidence (k := k) φ (coefficient C)) t) :=
    measurable_prodMk_right (measurable_confidence φ (coefficient_continuous C))
  exact (standardized_law C Z hz β p).measureReal_preimage h.nullMeasurableSet

/-- `sec:setproof`. Transport the extended expectation, including the
case of infinite expected length on the full real line. -/
theorem raw_expected (φ : Test Data) (β : ℝ) (p : Fin k → ℝ)
    (ν : Measure ℝ) [SFinite ν] :
    expected (rawLaw C Z (β,p)) ν (rawConfidence C Z φ) =
    expected (structuralLaw C k (β,designEquiv Z hz p)) ν (confidence φ (coefficient C)) := by
  rw [tonelli (measurable_rawConfidence C Z hz φ),
    tonelli (measurable_confidence φ (coefficient_continuous C))]
  apply lintegral_congr_ae
  refine ae_of_all _ fun t => ?_
  have h : MeasurableSet (accepted (confidence (k := k) φ (coefficient C)) t) :=
    measurable_prodMk_right (measurable_confidence φ (coefficient_continuous C))
  exact (standardized_law C Z hz β p).measure_preimage h.nullMeasurableSet

/-- `cor:inversion`. Coverage, false inclusion and expected Lebesgue
length are stated under the sampling law of the original columns. -/
structure RawConclusions (α : ℝ) (φ ψ : Test Data) (β : ℝ) (p : Fin k → ℝ) : Prop where
  measurable : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), MeasurableSet (rawConfidence C Z χ)
  cover : ∀ χ ∈ ({φ,ψ} : Set (Test Data)),
    (rawLaw C Z (β,p)).real {Y | β ∈ candidates (rawConfidence C Z χ) Y} = 1-α
  excludes : p ≠ 0 → ∀ t : ℝ, t ≠ β →
    inclusion (rawLaw C Z (β,p)) (rawConfidence C Z ψ) t <
    inclusion (rawLaw C Z (β,p)) (rawConfidence C Z φ) t
  strict : p ≠ 0 → ∀ I : Set ℝ, 0 < volume I → volume I < ∞ →
    length (rawLaw C Z (β,p)) (volume.restrict I) (rawConfidence C Z ψ) <
    length (rawLaw C Z (β,p)) (volume.restrict I) (rawConfidence C Z φ)
  zero : p = 0 → ∀ I : Set ℝ, volume I < ∞ → ∀ χ ∈ ({φ,ψ} : Set (Test Data)),
    length (rawLaw C Z (β,p)) (volume.restrict I) (rawConfidence C Z χ) =
      volume.real I * (1-α)
  infinite : ∀ χ ∈ ({φ,ψ} : Set (Test Data)),
    expected (rawLaw C Z (β,p)) volume (rawConfidence C Z χ) = ∞

/-- `cor:inversion`. Pull back all conclusions simultaneously. Injectivity
of the design map preserves the distinction between zero and nonzero
first stages. -/
theorem raw_conclusions {α : ℝ} {φ ψ : Test Data} (β : ℝ) (p : Fin k → ℝ)
    (h : CoefficientConclusions k α φ ψ C β (designEquiv Z hz p)) :
    RawConclusions C Z α φ ψ β p := by
  have hp : p ≠ 0 → designEquiv Z hz p ≠ 0 :=
    fun hn he => hn ((designEquiv Z hz).injective (he.trans (map_zero _).symm))
  refine ⟨fun χ _ => measurable_rawConfidence C Z hz χ,?_,?_,?_,?_,?_⟩
  · intro χ hχ
    exact (raw_inclusion C Z hz χ β p β).trans (h.cover χ hχ)
  · intro hn t ht
    rw [raw_inclusion C Z hz,raw_inclusion C Z hz]
    exact h.excludes (hp hn) t ht
  · intro hn I hI hf
    unfold length
    rw [raw_expected C Z hz,raw_expected C Z hz]
    exact h.strict (hp hn) I hI hf
  · intro he I hf χ hχ
    unfold length
    rw [raw_expected C Z hz]
    exact h.zero (by rw [he,map_zero]) I hf χ hχ
  · intro χ hχ
    rw [raw_expected C Z hz]
    exact h.infinite χ hχ

/-- Corollary `cor:inversion` for the original Gaussian observations and
the circular experiment. The test and the gain constant precede all
designs, covariance frames, first stages and coefficient values. -/
theorem corollary_two_raw (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      (∀ (l : ℕ) (C : Coordinates) (Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ),
        Function.Injective Z.mulVec → ∀ (β : ℝ) (p : Fin (n+2) → ℝ),
          RawConclusions C Z α (knownRule n hα) ψ β p) ∧
      CircularConclusions (n+2) α δ (knownRule n hα) ψ := by
  obtain ⟨ψ,δ,imp,hc,hcirc⟩ := corollary_two n hα ξ hξ
  refine ⟨ψ,δ,imp,?_,hcirc⟩
  intro l C Z hz β p
  exact raw_conclusions C Z hz β p (hc C β _)

end CLRT.Inversion
