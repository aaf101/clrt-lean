module

public import CLRT.Evolution
public import CLRT.PoleKernel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Metric
namespace CLRT.Scale
open Nuisance

/-- The remaining quantitative estimates of `sec:derivative`. The
normalization uses B=1. The function evaluated on the segment is the
inverse-axis cutoff, and the comparison kernel is the actual finite sum. -/
structure PoleBounds (n : ℕ) (α c τ : ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ)
    (η K : ℝ) : Prop where
  eta : 0 < η
  radius : 200 * η < 1
  coeff : |(((n+2:ℕ):ℝ) - 1) * c| ≤ K
  disk : ∀ᶠ j in atTop, ∀ w ∈ closedBall (0 : ℂ) (200*η),
    let G := poleKernel n τ (A j) (μ j)
    ‖G w c‖ ≤ K ∧ ‖deriv (G w) c‖ ≤ K
  segment : ∀ᶠ j in atTop, ∀ t ∈ Icc η (2*η),
    let G := poleKernel n τ (A j) (μ j)
    let u := (axisCut n α (A j^2*t) : ℂ)
    let c₁ := (((n+2:ℕ):ℝ) - 1)*c
    ‖G t u‖ ≤ K/A j^4 ∧
    ‖(t:ℂ)*(u-c) - (c₁:ℂ)/(A j:ℂ)^2‖ ≤ K/A j^4 ∧
    ‖G t u - G t c - (u-c)*deriv (G t) c‖ ≤ K/A j^4

variable {n : ℕ} {α ξ c τ M η K : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ} {f : ℂ × ℂ → ℂ}

theorem PoleBounds.estimates (hb : PoleBounds n α c τ μ A η K)
    (hc : 0 < c) (ha : Tendsto A atTop atTop) :
    PoleEstimates A (fun j => poleKernel n τ (A j) (μ j)) (fun x => ↑(axisCut n α x))
      c ((((n+2:ℕ):ℝ) - 1)*c) η K := by
  refine ⟨hb.eta,hb.radius.le,hb.coeff,ha,?_,hb.segment⟩
  filter_upwards [hb.disk] with j hj
  have hκ (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (200*η)) : w.re < 1 :=
    (Complex.re_le_norm w).trans_lt ((mem_closedBall_zero_iff.mp hw).trans_lt hb.radius)
  have hu := Complex.ofReal_mem_slitPlane.mpr hc
  exact ⟨fun w hw => (poleKernel_kappa_diff _ _ _ _ (hκ w hw) hu).differentiableWithinAt,
    fun w hw => (poleKernel_deriv_kappa_diff _ _ _ _ (hκ w hw) hu).differentiableWithinAt,hj⟩


/-- Two quantitative tasks in `sec:derivative`. The first concerns the
disk and interpolation segment. The second identifies the time-one
limit locally uniformly near the limiting critical value. -/
def PoleStep (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ c τ M : ℝ) : Prop :=
  ∀ μ A f, Vanishing n hα ξ τ μ A → Tiny n (axisCut n α) μ A →
    (∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0) →
    Tracks n τ μ A (fun _ => 1) f →
    (∃ η K, PoleBounds n α c τ μ A η K) ∧
    ∃ U : Set ℂ, IsOpen U ∧ (c:ℂ) ∈ U ∧ U ⊆ Complex.slitPlane ∧
      TendstoLocallyUniformlyOn (fun j => poleKernel n τ (A j) (μ j) 0)
        (fun z => 2 * (τ:ℂ) * f (1,Complex.sqrt (z/τ))) atTop U

/-- Appendix E. The two limits of the derivative cannot agree.
All scale and convergence data refer to the very same subsequence. -/
theorem PoleStep.contradiction (he : PoleStep n hα ξ c τ M)
    (hc : 0 < c) (hτ : 0 < τ) (hM : 3 < M)
    (hs : SpectralStep (Real.sqrt (c/τ)) M)
    (hv : Vanishing n hα ξ τ μ A) (ht : Tiny n (axisCut n α) μ A)
    {m : ℕ → ℕ} (hm : ∀ j, Best (0 : Fin (n+2)) (μ j) (A j) τ M (m j))
    (hl : Tracks n τ μ A (fun j => 2^m j) f) (hd : Evolution M f)
    (hb : Dirichlet (Real.sqrt (c/τ)) f) : False := by
  obtain ⟨lam,K,g,hlam,h4,hp⟩ := hs _ hd hb
  have hfix := Tracks.fixed hM hv.positive hm hl hlam h4
  have hbest : ∀ᶠ j in atTop, Best (0 : Fin (n+2)) (μ j) (A j) τ M 0 := by
    filter_upwards [hfix] with j hj
    have h0 : m j = 0 := by
      by_contra h
      exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) h).ne' hj
    simpa only [h0] using hm j
  obtain ⟨⟨η,K',hest⟩,U,ho,hu,hsub,hlim⟩ :=
    he μ A f hv ht hbest (hl.replace (B' := fun _ => 1) hfix)
  exact no_calibrated_profile (n+2) (by omega) hc hτ hp (hest.estimates hc hv.growth)
    ho hu (Eventually.of_forall fun j => (poleKernel_zero_diff _ _ _ _).mono hsub) hlim

end CLRT.Scale
