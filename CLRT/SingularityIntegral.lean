module

public import CLRT.SingularityPositiveDef
public import CLRT.AnalyticAverage
import Mathlib.Tactic.Linarith

/-!
# Taylor coefficients under an integral

A local integrable envelope on a common closed disk bounds every
derivative on every strictly smaller disk by Cauchy's estimates.
Differentiation under the integral sign then applies at every order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
namespace CLRT.Singularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem derivative_measurable (F : Ω → ℂ → ℂ) {D : Set ℂ} {x : ℂ}
    (hx : D ∈ 𝓝 x) (hm : ∀ z ∈ D, AEStronglyMeasurable (fun p => F p z) μ)
    (hd : ∀ p, DifferentiableAt ℂ (F p) x) :
    AEStronglyMeasurable (fun p => deriv (F p) x) μ := by
  classical
  let G (t : ℂ) (p : Ω) := if x+t ∈ D then t⁻¹ • (F p (x+t) - F p x) else 0
  have hg (t : ℂ) : AEStronglyMeasurable (G t) μ := by
    by_cases h : x+t ∈ D
    · simpa only [G,h,↓reduceIte,Pi.smul_def,Pi.sub_def] using
        ((hm _ h).sub (hm x (mem_of_mem_nhds hx))).const_smul t⁻¹
    · simp only [G,h,↓reduceIte]
      exact aestronglyMeasurable_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) hg (ae_of_all _ fun p => ?_)
  have h : Tendsto (fun t : ℂ => x+t) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0} : Set ℂ)ᶜ) (tendsto_id (α := ℂ) (x := 𝓝 0))).const_add x
  refine (hasDerivAt_iff_tendsto_slope_zero.mp (hd p).hasDerivAt).congr' ?_
  filter_upwards [h.eventually hx] with t ht
  exact (ite_eq_left ht).symm

private theorem derivative_analytic {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) z := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ _ ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem derivative_majorant {f : ℂ → ℂ} {x y z : ℂ} {r δ B : ℝ}
    (ha : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ w ∈ closedBall x r, ‖f w‖ ≤ B)
    (hδ : 0 < δ) (hd : 2*δ + dist z x ≤ r) (hy : y ∈ ball z δ) (j : ℕ) :
    ‖iteratedDeriv j f y‖ ≤ j.factorial * B / δ^j := by
  have hs : closedBall y δ ⊆ closedBall x r := closedBall_subset_closedBall'
    (by linarith [mem_ball.mp hy,dist_triangle y z x])
  have hf : DiffContOnCl ℂ f (ball y δ) :=
    (ha.differentiableOn.mono (closure_ball_subset_closedBall.trans hs)).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hδ hf
    (fun w hw => hb w (hs (sphere_subset_closedBall hw)))

private theorem derivatives_under_integral (F : Ω → ℂ → ℂ) {x : ℂ}
    (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ) {r : ℝ}
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall x r))
    {B : Ω → ℝ} (hi : Integrable B μ)
    (hb : ∀ p, ∀ z ∈ closedBall x r, ‖F p z‖ ≤ B p) (j : ℕ) :
    ∀ z ∈ ball x r, Integrable (fun p => iteratedDeriv j (F p) z) μ ∧
      (∫ p, iteratedDeriv j (F p) z ∂μ) = iteratedDeriv j (fun w => ∫ p, F p w ∂μ) z := by
  induction j with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_zero,and_true]
    exact hi.mono' (hm z) (ae_of_all _ fun p => hb p z (ball_subset_closedBall hz))
  | succ j ih =>
    intro z hz
    let δ := (r - dist z x)/2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball.mp hz))
    have hd : 2*δ + dist z x ≤ r := by unfold δ; linarith
    have hsub : ball z δ ⊆ ball x r := ball_subset_ball' (by linarith)
    let G (p : Ω) := iteratedDeriv j (F p)
    have hg (p : Ω) (y) (hy : y ∈ ball x r) : DifferentiableAt ℂ (G p) y :=
      (derivative_analytic (ha p y (ball_subset_closedBall hy)) j).differentiableAt
    have hn := isOpen_ball.mem_nhds hz
    have hm' := derivative_measurable G hn
      (μ := μ) (fun y hy => (ih y hy).1.aestronglyMeasurable) (fun p => hg p z hz)
    have hbound (p : Ω) (y : ℂ) (hy : y ∈ ball z δ) :
        ‖deriv (G p) y‖ ≤ (j+1).factorial * B p / δ^(j+1) := by
      rw [show deriv (G p) = iteratedDeriv (j+1) (F p) from iteratedDeriv_succ.symm]
      exact derivative_majorant (ha p) (hb p) hδ hd hy _
    have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w p => G p w) (F' := fun w p => deriv (G p) w)
      (ball_mem_nhds z hδ) (Eventually.mono hn (fun y hy => (ih y hy).1.aestronglyMeasurable))
      (ih z hz).1 hm' (ae_of_all _ hbound)
      ((hi.const_mul ((j+1).factorial:ℝ)).div_const (δ^(j+1)))
      (ae_of_all _ fun p y hy => (hg p y (hsub hy)).hasDerivAt)
    have hEq : (fun y => ∫ p, G p y ∂μ) =ᶠ[𝓝 z] iteratedDeriv j (fun w => ∫ p, F p w ∂μ) :=
      Eventually.mono hn (fun y hy => (ih y hy).2)
    simp only [iteratedDeriv_succ]
    exact ⟨he.1,he.2.deriv.symm.trans hEq.deriv_eq⟩

/-- `lem:singularity`. A single integrable bound on a common disk
permits integration of Taylor coefficients at every order. -/
theorem coeff_integral (F : Ω → ℂ → ℂ) {x : ℂ}
    (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ) {r : ℝ} (hr : 0 < r)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall x r))
    {B : Ω → ℝ} (hi : Integrable B μ)
    (hb : ∀ p, ∀ z ∈ closedBall x r, ‖F p z‖ ≤ B p) (j : ℕ) :
    Integrable (fun p => coeff (F p) x j) μ ∧
      (∫ p, coeff (F p) x j ∂μ) = coeff (fun z => ∫ p, F p z ∂μ) x j := by
  obtain ⟨hj,he⟩ := derivatives_under_integral F hm ha hi hb j x (mem_ball_self hr)
  refine ⟨hj.div_const _,?_⟩
  unfold coeff
  rw [integral_div,he]

end CLRT.Singularity
