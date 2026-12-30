module

public import CLRT.VanishingScale
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphy of the likelihood comparison

In Appendix C.2 either square root of wc gives the same comparison.
Locally away from zero we choose a branch by centering the argument at
one. At zero the comparison extends by the removable singularity theorem.
-/

@[expose] public section
noncomputable section
open Filter Metric Topology Set

namespace CLRT.Scale

variable {k : ℕ} {F : ℂ → ℂ}

private theorem square_root (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

/-- Independence of the sign of the square root in `eq:J` and `eq:tiny`. -/
theorem Tavg_root (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) (w c : ℂ)
    {r : ℂ} (hr : r^2 = w*c) :
    Tavg i A μ w c (Complex.sqrt (w*c)) = Tavg i A μ w c r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((square_root _).trans hr.symm) with h|h
  · rw [h]
  · rw [h,Tavg_neg]

private theorem avg_differentiable (i : Fin k) (A : ℝ) (μ : FinitePrior Alt)
    {g : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun w => Tavg i A μ w (F w) (g w)) z := by
  have h : Differentiable ℂ (sphereEntire k) := fun w => (sphereEntire_hasDerivAt i w).differentiableAt
  unfold Tavg
  apply DifferentiableAt.fun_sum
  intro x _
  simp only [J,comparison,Yzero,step]
  fun_prop

private theorem analytic_off_zero (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (hz : z ≠ 0) (hne : F z ≠ 0) :
    DifferentiableAt ℂ (fun w => Tavg i A μ w (F w) (Complex.sqrt (w*F w))) z := by
  let b := z * F z
  have hb : b ≠ 0 := mul_ne_zero hz hne
  let g := fun w => w*F w/b
  have hg : DifferentiableAt ℂ g z := (differentiableAt_id.mul hF).div_const _
  have hs : g z ∈ Complex.slitPlane := by
    show b/b ∈ Complex.slitPlane
    rw [div_self hb]
    exact Complex.one_mem_slitPlane
  let R := fun w => Complex.sqrt b * Complex.sqrt (g w)
  have hR : DifferentiableAt ℂ R z :=
    ((Complex.differentiableAt_sqrt hs).comp z hg).const_mul _
  have he : (fun w => Tavg i A μ w (F w) (Complex.sqrt (w*F w))) =
      fun w => Tavg i A μ w (F w) (R w) := by
    funext w
    apply Tavg_root
    rw [show R w = Complex.sqrt b * Complex.sqrt (g w) from rfl, mul_pow, square_root, square_root]
    exact mul_div_cancel₀ _ hb
  rw [he]
  exact avg_differentiable i A μ hF hR

private theorem continuous_at_zero (i : Fin k) (A : ℝ) (μ : FinitePrior Alt)
    (hF : ContinuousAt F 0) :
    ContinuousAt (fun w => Tavg i A μ w (F w) (Complex.sqrt (w*F w))) 0 := by
  have h : Continuous (sphereEntire k) := Differentiable.continuous (𝕜 := ℂ)
    (fun w => (sphereEntire_hasDerivAt i w).differentiableAt)
  have hg : ContinuousAt (fun w => Complex.sqrt (w*F w)) 0 :=
    (Complex.continuousAt_sqrt (z := 0*F 0) (Or.inl (by simp))).comp (f := fun w => w*F w)
      (continuousAt_id.mul hF)
  unfold Tavg
  simp only [J,comparison,Yzero,step]
  fun_prop

/-- At each point of the comparison in `eq:tiny` where the critical value
has a nonzero analytic continuation, the finite comparison is complex
differentiable. In particular, this holds at the branch point w = 0. -/
theorem comparison_differentiableAt (i : Fin k) (A : ℝ) (μ : FinitePrior Alt)
    {z : ℂ} (hF : AnalyticAt ℂ F z) (hne : F z ≠ 0) :
    DifferentiableAt ℂ (fun w => Tavg i A μ w (F w) (Complex.sqrt (w*F w))) z := by
  by_cases hz : z = 0
  · subst z
    let s := {w : ℂ | AnalyticAt ℂ F w ∧ F w ≠ 0}
    have hs : s ∈ 𝓝 (0:ℂ) :=
      hF.eventually_analyticAt.and (hF.continuousAt.tendsto.eventually_ne hne)
    refine DifferentiableOn.differentiableAt ?_ hs
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
      ⟨?_, continuous_at_zero i A μ hF.continuousAt⟩
    intro w hw
    exact (analytic_off_zero i A μ hw.1.1.differentiableAt hw.2 hw.1.2).differentiableWithinAt
  exact analytic_off_zero i A μ hF.differentiableAt hz hne

/-- Complex differentiability on the closed disk for the analytic propagation
step of `eq:tiny`. The sign of the root need not be chosen continuously. -/
theorem comparison_analytic (i : Fin k) (A : ℝ) (μ : FinitePrior Alt)
    {F : ℂ → ℂ} {r : ℝ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 r))
    (hne : ∀ w ∈ Metric.closedBall (0:ℂ) r, F w ≠ 0) :
    DifferentiableOn ℂ (fun w => Tavg i A μ w (F w) (Complex.sqrt (w*F w)))
      (Metric.closedBall 0 r) :=
  fun z hz => (comparison_differentiableAt i A μ (hF z hz) (hne z hz)).differentiableWithinAt

end CLRT.Scale
