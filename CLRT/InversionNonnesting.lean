module
public import CLRT.InversionRaw

/-! Section 2. The two confidence sets are not ordered pointwise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Inversion
open Raw Conditional

private theorem transfer {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set Ω}
    (hac : μ ≪ ν) (h : 0 < μ.real A) : 0 < ν.real A := by
  exact ENNReal.toReal_pos (hac.pos_mono
    (pos_iff_ne_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top μ A)).not.mp h.ne'))).ne'
    (measure_ne_top ν A)

private theorem crossing {Ω : Type*} [MeasurableSpace Ω]
    {μ ν η : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : μ.real A = μ.real B) (hlt : ν.real A < ν.real B)
    (hν : ν ≪ μ) (hμ : μ ≪ η) :
    0 < η.real (A \ B) ∧ 0 < η.real (B \ A) := by
  have hI := hA.inter hB
  have h₁ : 0 < ν.real (B \ A) := by
    rw [show B \ A = B \ (A ∩ B) by ext; simp,measureReal_sdiff inter_subset_right hI]
    exact sub_pos.mpr (lt_of_le_of_lt (measureReal_mono inter_subset_left) hlt)
  have h₂ : 0 < μ.real (B \ A) := transfer hν h₁
  refine ⟨transfer hμ ?_,transfer hμ h₂⟩
  rw [show A \ B = A \ (A ∩ B) by ext; simp,measureReal_sdiff inter_subset_left hI,h]
  rwa [show B \ A = B \ (A ∩ B) by ext; simp,measureReal_sdiff inter_subset_right hI] at h₂

variable {k l : ℕ} {φ ψ : Test Data} {α ξ δ : ℝ}

/-- Discussion of Corollary 2. Under every sampling law, each fixed
coefficient has positive probability of being added to the CLRT set
and positive probability of being removed from it. -/
theorem nonnesting (j : Fin k) (hα : α < 1) (imp : Improvement k α ξ φ ψ δ)
    (hb : φ.Binary) (hs : CondSimilar α (asTest φ k)) (C : Coordinates)
    (β : ℝ) (w : Fin k → ℝ) (t : ℝ) :
    let μ := structuralLaw C k (β,w)
    let E := confidence (k:=k) ψ (coefficient C)
    let F := confidence (k:=k) φ (coefficient C)
    0 < μ.real {p | t ∈ candidates E p \ candidates F p} ∧
    0 < μ.real {p | t ∈ candidates F p \ candidates E p} := by
  have hc := coefficient_conclusions j hα imp hb hs C t 0
  let v : Fin k → ℝ := Pi.single j 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h j
  have ha := coefficient_conclusions j hα imp hb hs C (t+1) v
  apply crossing (μ:=structuralLaw C k (t,0)) (ν:=structuralLaw C k (t+1,v))
    (A:=accepted (confidence ψ (coefficient C)) t)
    (B:=accepted (confidence φ (coefficient C)) t)
    (measurable_prodMk_right hc.measurable.2) (measurable_prodMk_right hc.measurable.1)
  · exact (hc.cover ψ (by simp)).trans (hc.cover φ (by simp)).symm
  · exact ha.excludes hv t (by simp)
  · exact (gaussian_ac _ _).prod (gaussian_ac _ _)
  · exact (gaussian_ac _ _).prod (gaussian_ac _ _)

/-- Both failures of inclusion persist on the original sample space. -/
theorem raw_nonnesting (j : Fin k) (hα : α < 1) (imp : Improvement k α ξ φ ψ δ)
    (hb : φ.Binary) (hs : CondSimilar α (asTest φ k)) (C : Coordinates)
    (Z : Matrix (Fin (k+l)) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    (β : ℝ) (w : Fin k → ℝ) (t : ℝ) :
    let μ := rawLaw C Z (β,w)
    let E := rawConfidence C Z ψ
    let F := rawConfidence C Z φ
    0 < μ.real {p | t ∈ candidates E p \ candidates F p} ∧
    0 < μ.real {p | t ∈ candidates F p \ candidates E p} := by
  have h := nonnesting j hα imp hb hs C β (designEquiv Z hz w) t
  have hf (χ : Test Data) : MeasurableSet
      (accepted (confidence (k:=k) χ (coefficient C)) t) :=
    measurable_prodMk_right (measurable_confidence χ (coefficient_continuous C))
  have hp := standardized_law C Z hz β w
  exact ⟨h.1.trans_eq (hp.measureReal_preimage ((hf ψ).diff (hf φ)).nullMeasurableSet).symm,
    h.2.trans_eq (hp.measureReal_preimage ((hf φ).diff (hf ψ)).nullMeasurableSet).symm⟩

end CLRT.Inversion

