module

public import CLRT.CHJReversalPower
public import CLRT.CHJScoreWAP
public import CLRT.FirstRelative

/-!
# Reversals under moving weights

The strict weighted comparison implies a set of alternatives of positive
weight. The scale of that comparison and the location of those alternatives
are separate conclusions.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
namespace CLRT.CHJ
open FirstOrder

variable {k : ℕ}

/-- Discussion of `prop:firstorder`. A strict weighted improvement in
power implies strict improvement on a set of positive prior probability. -/
theorem positive_reversal (δ R : ℝ) (ψ φ : Test (Columns k)) (h : WAP δ φ R < WAP δ ψ R) :
    0 < mix k {p | pointPower δ R φ p < pointPower δ R ψ p} := by
  by_contra! hz
  have he : ∀ᵐ p ∂mix k, pointPower δ R ψ p ≤ pointPower δ R φ p := by
    rw [ae_iff]
    simpa only [not_le] using nonpos_iff_eq_zero.mp hz
  rw [wap_mix,wap_mix] at h
  exact h.not_ge (integral_mono_ae (power_integrable _ _ _) (power_integrable _ _ _) he)

private theorem mix_nonnull (k : ℕ) : ∀ᵐ p ∂mix k, p.1 ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ β ∂gaussianReal 0 1, β ≠ 0 := by
    rw [ae_iff]
    simp
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- Discussion following `prop:firstorder`. Restricting to nonnull
coefficients and unit prior directions preserves the positive mass.
For positive R these are identified alternatives by `point_identified`. -/
theorem positive_reversal_identified (j : Fin k) (δ R : ℝ) (ψ φ : Test (Columns k))
    (h : WAP δ φ R < WAP δ ψ R) :
    0 < mix k {p | p.1 ≠ 0 ∧ colSq p.2 = 1 ∧ pointPower δ R φ p < pointPower δ R ψ p} := by
  apply (positive_reversal δ R ψ φ h).trans_eq
  apply measure_congr
  filter_upwards [mix_nonnull k,mix_unit j] with p hp hu
  simp [hp,hu]

/-- Discussion following `prop:firstorder`. Every fixed finite grid of
column means eventually lies strictly inside the sphere of radius R. -/
theorem finite_grid_off {G : Set (Columns k)} (hG : G.Finite) :
    ∀ᶠ R : ℝ in atTop, ∀ m ∈ G, colSq m.1 + colSq m.2 < R^2 := by
  apply hG.eventually_all.mpr
  intro m _
  exact (tendsto_pow_atTop two_ne_zero).eventually (eventually_gt_atTop _)

/-- `prop:firstorder`, `sec:chjproof`. Even when the competing level
test changes with R, an eventual WAP gain over the CLRT is `o(1/R)`
under the fixed-radius normal coefficient weights. -/
theorem outer_gap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    (ψ : ℝ → Test (Columns (n+2)))
    (hs : ∀ᶠ R in atTop, ∀ m, (∫ y, (ψ R).reject y ∂columnsLaw 0 m) ≤ α)
    (h : ∀ᶠ R in atTop, WAP δ (asTest (knownRule n hα) (n+2)) R ≤ WAP δ (ψ R) R) :
    Tendsto (fun R => R * (WAP δ (ψ R) R - WAP δ (asTest (knownRule n hα) (n+2)) R))
      atTop (𝓝 0) := by
  let w := gaussianPDFReal 0 1
  let φ := (clrtLevel n hα).1
  let I := fun R : ℝ => ⨅ τ : LevelTest (n+2) α, averageError (prior δ) w τ.1 R
  have hi : (∫ β, w β) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  obtain ⟨hφ,hI⟩ := chj_limit n hα δ
  have hu : Tendsto (fun R => R * (averageError (prior δ) w φ R - I R)) atTop (𝓝 0) := by
    have ht := hφ.sub hI
    rw [sub_self] at ht
    simp only [mul_sub]
    exact ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ),h] with R hR hh
    exact mul_nonneg hR.le (sub_nonneg.mpr hh)
  · filter_upwards [eventually_gt_atTop (0:ℝ),hs] with R hR hh
    let τ : LevelTest (n+2) α := ⟨ψ R,hh⟩
    have he : I R ≤ averageError (prior δ) w (ψ R) R :=
      inf_le_error (prior δ) (gaussianPDFReal_nonneg 0 1) τ R
    apply mul_le_mul_of_nonneg_left _ hR.le
    apply le_trans _ (sub_le_sub_left he _)
    rw [error_eq _ hi,error_eq _ hi,sub_sub_sub_cancel_left]
    exact le_rfl

end CLRT.CHJ
