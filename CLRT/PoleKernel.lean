module

public import CLRT.AngularKernelLaw
public import CLRT.Nuisance

/-!
# Analyticity of the finite-prior kernel at the pole

Appendix E. Use the principal roots separately on Re κ < 1 and
the slit plane for c. The normalization depends only on the prior
and fixed scales. Joint analyticity permits differentiation in κ
after taking the vertical c derivative.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace CLRT.Scale

/-- The normalized G in Appendix E, using the finite-prior average. -/
def poleKernel (n : ℕ) (τ A : ℝ) (μ : FinitePrior Alt) (κ c : ℂ) : ℂ :=
  Tavg (0 : Fin (n+2)) A μ (1-κ) c (Complex.sqrt (1-κ) * Complex.sqrt c) /
    (Nuisance.mass (0 : Fin (n+2)) μ A τ 1 : ℂ)

private theorem comparison_analyticAt {k : ℕ} (i : Fin k) (A : ℝ) (x : Alt)
    {p : ℂ × ℂ} {w c r : ℂ × ℂ → ℂ}
    (hw : AnalyticAt ℂ w p) (hc : AnalyticAt ℂ c p) (hr : AnalyticAt ℂ r p) :
    AnalyticAt ℂ (fun z => comparison k A (w z) (c z) (r z) x) p := by
  have hs : Differentiable ℂ (sphereEntire k) :=
    fun z => (sphereEntire_hasDerivAt i z).differentiableAt
  have hy : AnalyticAt ℂ (fun z => Yzero A (w z) (c z) x) p :=
    (((analyticAt_const.fun_sub hw).fun_mul analyticAt_const).fun_mul
      analyticAt_const).fun_sub (hc.fun_mul analyticAt_const)
  have ht {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f p) :
      AnalyticAt ℂ (fun z => step A (w z) (f z) x) p :=
    (analyticAt_const.fun_mul hw).fun_add (analyticAt_const.fun_mul hf)
  have he {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f p) :
      AnalyticAt ℂ (fun z => sphereEntire k (Yzero A (w z) (c z) x +
        (x.a : ℂ) * step A (w z) (f z) x)) p :=
    (hs.analyticAt _).comp (hy.fun_add (analyticAt_const.fun_mul (ht hf)))
  exact (((he hr).fun_add (he hr.fun_neg)).div_const.fun_sub
    ((hs.analyticAt _).comp hy)).div_const

variable (n : ℕ) (τ A : ℝ) (μ : FinitePrior Alt) {κ c : ℂ}

/-- Joint analyticity throughout the domain of the two selected roots. -/
theorem poleKernel_analytic (hκ : κ.re < 1) (hc : c ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => poleKernel n τ A μ p.1 p.2) (κ,c) := by
  have h₁ : 1-κ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simpa using sub_pos.mpr hκ))
  have hw : AnalyticAt ℂ (fun p : ℂ × ℂ => 1-p.1) (κ,c) :=
    analyticAt_const.fun_sub analyticAt_fst
  have hy : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (κ,c) := analyticAt_snd
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane
  have hr : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      Complex.sqrt (1-p.1) * Complex.sqrt p.2) (κ,c) :=
    ((hs _ h₁).comp_of_eq hw rfl).fun_mul ((hs _ hc).comp_of_eq hy rfl)
  unfold poleKernel Tavg
  apply AnalyticAt.div_const
  refine Finset.analyticAt_fun_sum _ fun x _ => ?_
  exact analyticAt_const.fun_mul (comparison_analyticAt (0 : Fin (n+2)) A x hw hy hr).div_const

theorem poleKernel_kappa_diff (hκ : κ.re < 1) (hc : c ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun z => poleKernel n τ A μ z c) κ :=
  ((poleKernel_analytic n τ A μ hκ hc).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl).differentiableAt

theorem poleKernel_c_diff (hκ : κ.re < 1) (hc : c ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (poleKernel n τ A μ κ) c :=
  ((poleKernel_analytic n τ A μ hκ hc).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl).differentiableAt

theorem poleKernel_zero_diff :
    DifferentiableOn ℂ (poleKernel n τ A μ 0) Complex.slitPlane :=
  fun _ hc => (poleKernel_c_diff n τ A μ (by simp) hc).differentiableWithinAt

/-- Vertically differentiating the finite-prior kernel preserves joint
analyticity. The vertical derivative equals evaluation of the Fréchet
derivative in the direction (0,1) throughout a neighborhood. -/
theorem poleKernel_deriv_analytic (hκ : κ.re < 1) (hc : c ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (poleKernel n τ A μ p.1) p.2) (κ,c) := by
  have h := poleKernel_analytic n τ A μ hκ hc
  have hv := ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp h.fderiv
  apply hv.congr
  filter_upwards [h.eventually_analyticAt] with p hp
  have ht : HasDerivAt (fun y : ℂ => (p.1,y)) (0,(1:ℂ)) p.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2).hasDerivAt
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2 ht rfl).deriv.symm

theorem poleKernel_deriv_kappa_diff (hκ : κ.re < 1) (hc : c ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun z => deriv (poleKernel n τ A μ z) c) κ :=
  ((poleKernel_deriv_analytic n τ A μ hκ hc).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl).differentiableAt

end CLRT.Scale
