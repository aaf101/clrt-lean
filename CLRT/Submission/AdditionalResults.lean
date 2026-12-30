module

public import CLRT.InversionRaw

/-!
# Realized confidence-set lengths

In the discussion following `cor:inversion`, strict expected length reduction at one
signal and equal expected lengths at zero signal imply that each procedure can give
the shorter realized set. Both comparisons concern the same rule from `thm:main`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace CLRT.Submission
open Inversion Raw Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem shorter_of_equal_means {μ₀ μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (h₀ : μ₀ ≪ μ) (hf : Integrable f μ₀) (hg : Integrable g μ₀)
    (heq : (∫ x, f x ∂μ₀) = ∫ x, g x ∂μ₀) (hne : ¬ f =ᵐ[μ₀] g) :
    0 < μ.real {x | f x < g x} := by
  apply lt_of_le_of_ne measureReal_nonneg
  intro h
  have hle : g ≤ᵐ[μ₀] f := by
    rw [Filter.EventuallyLE, ae_iff]
    simp only [not_le]
    exact h₀ ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h.symm)
  exact hne ((integral_eq_iff_of_ae_le hg hf hle).mp heq.symm).symm

private theorem length_as_integral (μ : Measure Ω) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {E : Set (Ω × ℝ)} (hE : MeasurableSet E) :
    length μ ν E = ∫ x, ν.real (candidates E x) ∂μ :=
  (integral_toReal (measurable_measure_prodMk_left (ν := ν) hE).aemeasurable
    (ae_of_all μ (fun _ => measure_lt_top _ _))).symm

private theorem both_shorter {μ₀ μ₁ μ : Measure Ω} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {E F : Set (Ω × ℝ)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h₁ : μ₁ ≪ μ₀) (h₀ : μ₀ ≪ μ)
    (heq : length μ₀ ν E = length μ₀ ν F) (hlt : length μ₁ ν E < length μ₁ ν F) :
    0 < μ.real {x | ν.real (candidates E x) < ν.real (candidates F x)} ∧
    0 < μ.real {x | ν.real (candidates F x) < ν.real (candidates E x)} := by
  rw [length_as_integral _ _ hE, length_as_integral _ _ hF] at heq hlt
  have hne : ¬ (fun x => ν.real (candidates E x)) =ᵐ[μ₀] fun x => ν.real (candidates F x) :=
    fun h => hlt.ne (integral_congr_ae (h₁.ae_eq h))
  have hi {A : Set (Ω × ℝ)} (hA : MeasurableSet A) :
      Integrable (fun x => ν.real (candidates A x)) μ₀ :=
    Measure.integrable_measure_prodMk_left hA (measure_ne_top _ _)
  exact ⟨shorter_of_equal_means h₀ (hi hE) (hi hF) heq hne,
    shorter_of_equal_means h₀ (hi hF) (hi hE) heq.symm (fun h => hne h.symm)⟩

private theorem raw_ac {k m : ℕ} (C : Coordinates) (Z : Matrix (Fin m) (Fin k) ℝ)
    (p q : ℝ × (Fin k → ℝ)) : rawLaw C Z p ≪ rawLaw C Z q := by
  have h : (rawLaw C Z p).map (B C m) ≪ (rawLaw C Z q).map (B C m) := by
    rw [rawLaw_map_B, rawLaw_map_B]
    exact (gaussian_ac _ _).prod (gaussian_ac _ _)
  simpa only [MeasurableEquiv.map_symm_map] using h.map (B C m).symm.measurable

/-- After `cor:inversion` (Corollary 2), for any one improvement from `thm:main`
at known covariance, each strict ordering of realized lengths has positive probability
under every parameter, including a zero first stage. The full-sample comparison holds
on every bounded interval of positive length, more generally on every domain of
positive finite Lebesgue measure. The circular comparison uses one half-period. -/
theorem realized_lengths (n : ℕ) {α ξ δ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {ψ : Test Data} (imp : Improvement (n+2) α ξ (knownRule n hα) ψ δ) :
    (∀ (l : ℕ) (C : Coordinates) (Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ),
      Function.Injective Z.mulVec → ∀ (β : ℝ) (p : Fin (n+2) → ℝ) (I : Set ℝ),
      0 < volume I → volume I < ∞ →
      let P := rawLaw C Z (β,p)
      let L := fun (χ : Test Data) (Y : Columns ((n+2)+l)) =>
        volume.real (candidates (rawConfidence C Z χ) Y ∩ I)
      0 < P.real {Y | L ψ Y < L (knownRule n hα) Y} ∧
      0 < P.real {Y | L (knownRule n hα) Y < L ψ Y}) ∧
    (∀ (R : ℝ) (u : Fin (n+2) → ℝ) (v : ℝ × ℝ), colSq u = 1 → v.1^2 + v.2^2 = 1 →
      let P := Inversion.signalLaw R u v
      let L := fun (χ : Test Data) (D : Columns (n+2)) =>
        arc.real (candidates (confidence χ circular) D)
      0 < P.real {D | L ψ D < L (knownRule n hα) D} ∧
      0 < P.real {D | L (knownRule n hα) D < L ψ D}) := by
  obtain ⟨hc,ha⟩ := confidence_sets n hα imp
  constructor
  · intro l C Z hz β p I hI hf
    have : IsFiniteMeasure (volume.restrict I) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have raw (q : Fin (n+2) → ℝ) := raw_conclusions C Z hz β q (hc C β _)
    let e : Fin (n+2) → ℝ := Pi.single 0 1
    have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
    have hzero := (raw 0).zero rfl I hf
    have h := both_shorter (measurable_rawConfidence C Z hz ψ)
      (measurable_rawConfidence C Z hz (knownRule n hα))
      (raw_ac C Z (β,e) (β,0)) (raw_ac C Z (β,0) (β,p))
      ((hzero ψ (by simp)).trans (hzero (knownRule n hα) (by simp)).symm)
      ((raw e).strict he I hI hf)
    have hrest (χ : Test Data) (Y : Columns ((n+2)+l)) :
        (volume.restrict I).real (candidates (rawConfidence C Z χ) Y) =
        volume.real (candidates (rawConfidence C Z χ) Y ∩ I) :=
      measureReal_restrict_apply (measurable_prodMk_left (measurable_rawConfidence C Z hz χ))
    simpa only [hrest] using h
  · intro R u v hu hv
    obtain ⟨hp,hg⟩ := ha.positive 1 u v zero_lt_one hu hv
    exact both_shorter (ha.borel ψ (by simp)) (ha.borel (knownRule n hα) (by simp))
      (μ₀ := Inversion.signalLaw 0 u v) (μ₁ := Inversion.signalLaw 1 u v)
      ((gaussian_ac _ _).prod (gaussian_ac _ _)) ((gaussian_ac _ _).prod (gaussian_ac _ _))
      ((ha.zero ψ (by simp) u v).trans (ha.zero (knownRule n hα) (by simp) u v).symm)
      (sub_pos.mp (hp.trans_le hg))

end CLRT.Submission
