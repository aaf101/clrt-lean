module

public import CLRT.ExtendedTV
public import CLRT.Infinity
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology

namespace CLRT.Extended
open Conditional (gaussian)
variable {n k : ℕ} {α ε : ℝ}


open Metric
/-- A prior with a density and compact support entirely on identified
alternatives, where the experiment is close to the central law. -/
theorem near_prior (C : Coordinates) (j : Fin k) (hε : 0 < ε) :
    ∃ W : Measure (ℝ × (Fin k → ℝ)), IsProbabilityMeasure W ∧ W ≪ volume ∧
      IsCompact W.support ∧ W.support ⊆ {θ | θ.1 ≠ C.β₀ ∧ θ.2 ≠ 0} ∧
      ∀ᵐ θ ∂W, tvDist (structuralLaw C k θ) (columnsLaw 0 0) < ε := by
  let _ : Nonempty (Fin k) := ⟨j⟩
  let β := C.β₀ + 1
  have hβ : β ≠ C.β₀ := (lt_add_one _).ne'
  have hav : ∀ᶠ v in 𝓝[≠] (0:Fin k → ℝ),
      v ≠ 0 ∧ tvDist (structuralLaw C k (β,v)) (columnsLaw 0 0) < ε :=
    (show ∀ᶠ v in 𝓝[≠] (0:Fin k → ℝ), v ≠ 0 from self_mem_nhdsWithin).and
      (((total_variation C k β).eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨v,hv,ht⟩ := hav.exists
  let p := (β,v)
  have ha : ∀ᶠ θ in 𝓝 p, (θ.1 ≠ C.β₀ ∧ θ.2 ≠ 0) ∧
      tvDist (structuralLaw C k θ) (columnsLaw 0 0) < ε :=
    ((continuous_fst.continuousAt.eventually_ne hβ).and
       (continuous_snd.continuousAt.eventually_ne hv)).and
      ((continuous_structural_tv C k).continuousAt.eventually (gt_mem_nhds ht))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.eventually_iff.mp ha
  let S := closedBall p r
  have hc : IsCompact S := isCompact_closedBall p r
  have h₀ : 0 < volume S :=
    (isOpen_ball.measure_pos volume ⟨p,mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)
  let W := ProbabilityTheory.cond volume S
  have hp : IsProbabilityMeasure W := by
    constructor
    rw [ProbabilityTheory.cond_apply hc.measurableSet,inter_univ]
    exact ENNReal.inv_mul_cancel h₀.ne' hc.measure_lt_top.ne
  have hW : ∀ᵐ θ ∂W, θ ∈ S :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hc.measurableSet)
  have hsup : W.support ⊆ S := Measure.support_subset_of_isClosed hc.isClosed hW
  exact ⟨W,hp,ProbabilityTheory.cond_absolutelyContinuous,
    hc.of_isClosed_subset Measure.isClosed_support hsup,
    fun _ h => (hs (hsup h)).1,hW.mono fun _ h => (hs h).2⟩

theorem wap_bound (C : Coordinates) (W : Measure (ℝ × (Fin k → ℝ))) [IsProbabilityMeasure W]
    {ψ : Test (Columns k)} (hψ : Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ)
    (hW : ∀ᵐ θ ∂W, tvDist (structuralLaw C k θ) (columnsLaw 0 0) < ε) :
    |wap W (structuralLaw C k) ψ - α| ≤ ε := by
  have hi : Integrable (power (structuralLaw C k) ψ) W := by
    refine Integrable.of_bound (continuous_structural_power C ψ).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun θ => ?_)
    have hp : power (structuralLaw C k) ψ θ ∈ Icc (0:ℝ) 1 := by
      let _ : ∀ θ, IsProbabilityMeasure (structuralLaw C k θ) := fun _ => by
        unfold structuralLaw; infer_instance
      exact power_mem _ _ _
    rw [norm_eq_abs,abs_of_nonneg hp.1]
    exact hp.2
  have hh : (∫ _ : ℝ × (Fin k → ℝ), α ∂W) = α := by simp
  rw [wap,← hh,← integral_sub hi (integrable_const _),← norm_eq_abs]
  have ht := norm_integral_le_of_norm_le (integrable_const (μ := W) ε)
    (f := fun θ => power (structuralLaw C k) ψ θ - α)
    (hW.mono fun θ h => by rw [norm_eq_abs]; exact (similar_bound hψ θ).trans h.le)
  simpa using ht

abbrev SimilarTest (C : Coordinates) (k : ℕ) (α : ℝ) :=
  {ψ : Test (Columns k) // Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ}

/-- Extended WAP-similarity. For each tolerance a single prior on
identified alternatives makes every similar rule within tolerance
of the best weighted average power. The prior can be chosen with
a density and compact support disjoint from the null. -/
theorem extended_wap (C : Coordinates) (j : Fin k) (α : ℝ) (hε : 0 < ε) :
    ∃ W : Measure (ℝ × (Fin k → ℝ)), IsProbabilityMeasure W ∧ W ≪ volume ∧
      IsCompact W.support ∧ W.support ⊆ {θ | θ.1 ≠ C.β₀ ∧ θ.2 ≠ 0} ∧
      ∀ ψ : SimilarTest C k α, (⨆ φ : SimilarTest C k α, wap W (structuralLaw C k) φ.1) <
        wap W (structuralLaw C k) ψ.1 + ε := by
  obtain ⟨W,hp,hw,hc,hs,hW⟩ := near_prior C j (show 0 < ε/3 by positivity)
  refine ⟨W,hp,hw,hc,hs,?_⟩
  intro ψ
  have hψ := abs_le.mp (wap_bound C W ψ.2 hW)
  have : Nonempty (SimilarTest C k α) := ⟨ψ⟩
  refine lt_of_le_of_lt (b := α + ε/3) (ciSup_le fun φ => ?_) (by linarith)
  have hφ := abs_le.mp (wap_bound C W φ.2 hW)
  linarith

end CLRT.Extended

