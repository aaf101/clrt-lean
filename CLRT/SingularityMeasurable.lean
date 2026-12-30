module

public import CLRT.SingularitySeries
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Recovering measurability from a real interval

In `lem:singularity`, parameter measurability just to the left of a
real center gives measurable derivatives there by difference quotients.
Their Taylor series supplies measurable sections on the complex disk.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
namespace CLRT.Singularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem measurable_left_limit {G : ℝ → Ω → ℂ} {g : Ω → ℂ} {x : ℝ}
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, AEStronglyMeasurable (G t) μ)
    (ht : ∀ p, Tendsto (fun t => G t p) (𝓝[<] x) (𝓝 (g p))) :
    AEStronglyMeasurable g μ := by
  classical
  let H (t : ℝ) := if AEStronglyMeasurable (G t) μ then G t else 0
  have hh (t : ℝ) : AEStronglyMeasurable (H t) μ := by
    unfold H
    split
    · assumption
    · exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[<] x) hh (ae_of_all _ fun p => ?_)
  refine (ht p).congr' ?_
  filter_upwards [hm] with t h
  simp only [H,h,↓reduceIte]

private theorem derivative_left {F : Ω → ℂ → ℂ} {x : ℝ}
    (hd : ∀ p, DifferentiableAt ℂ (F p) (x:ℂ))
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, AEStronglyMeasurable (fun p => F p t) μ) :
    AEStronglyMeasurable (fun p => deriv (F p) x) μ := by
  have hx : AEStronglyMeasurable (fun p => F p x) μ :=
    measurable_left_limit hm fun p =>
      (hd p).hasDerivAt.comp_ofReal.continuousAt.continuousWithinAt
  refine measurable_left_limit (x := x)
    (G := fun t p => slope (fun s : ℝ => F p s) x t) ?_ (fun p => ?_)
  · filter_upwards [hm] with t ht
    simp only [slope_def_module]
    exact (ht.sub hx).const_smul _
  · exact (hasDerivAt_iff_tendsto_slope.mp
      (hd p).hasDerivAt.comp_ofReal).mono_left (nhdsLT_le_nhdsNE x)

theorem derivative_sections {F : Ω → ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, AEStronglyMeasurable (fun p => F p t) μ)
    (j : ℕ) : AEStronglyMeasurable (fun p => iteratedDeriv j (F p) x) μ := by
  induction j generalizing F with
  | zero =>
    simp only [iteratedDeriv_zero]
    refine measurable_left_limit hm (fun p => ?_)
    exact (ha p _ (mem_closedBall_self hr.le)).differentiableAt.hasDerivAt.comp_ofReal.continuousAt.continuousWithinAt
  | succ j ih =>
    simp only [iteratedDeriv_succ']
    refine ih (F := fun p => deriv (F p)) (fun p z hz => (ha p z hz).deriv) ?_
    have he := (eventually_nhdsWithin_iff.mp hm).eventually_nhds
    have hu : ∀ᶠ t : ℝ in 𝓝 x, (t:ℂ) ∈ closedBall (x:ℂ) r :=
      (Complex.continuous_ofReal.tendsto x).eventually (closedBall_mem_nhds _ hr)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [he,hu] with t ht hz ht'
    apply derivative_left (fun p => (ha p _ hz).differentiableAt)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht] with s hs hs'
    exact hs (lt_trans hs' ht')

/-- `lem:singularity`. A common analytic disk and one-sided real
measurability suffice for the complex sections of the kernels. -/
theorem measurable_extension {F : Ω → ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, AEStronglyMeasurable (fun p => F p t) μ) :
    ∀ z ∈ closedBall (x:ℂ) (r/2), AEStronglyMeasurable (fun p => F p z) μ := by
  intro z hz
  have hz' : z ∈ ball (x:ℂ) r := closedBall_subset_ball (half_lt_self hr) hz
  have he : (fun p => F p z) =
      (fun p => ∑' j : ℕ, coeff (F p) x j * (z-x)^j) :=
    funext fun p => (coeff_series (ha p) hz').tsum_eq.symm
  rw [he]
  apply AEStronglyMeasurable.tsum
  intro j
  simp only [coeff,div_eq_mul_inv]
  exact ((derivative_sections hr ha hm j).mul_const _).mul_const _

end CLRT.Singularity
