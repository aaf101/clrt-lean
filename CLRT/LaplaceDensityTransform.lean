module

public import CLRT.LaplaceDensityDefs
public import CLRT.LaplaceLT
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FunProp

/-! Coefficients of finite-interval Laplace transforms in `lem:cal`. -/

@[expose] public section
noncomputable section
open Set Filter Metric Topology MeasureTheory
namespace CLRT.Laplace

variable {B : ℂ → ℂ → ℂ} {U : Set ℂ} {d : ℝ} {w : ℂ}

private theorem real_ball (hd : d ∈ Ioo (0:ℝ) 1)
    {r : ℝ} (hr : r ∈ Icc 0 d) : (r:ℂ) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, Complex.norm_of_nonneg hr.1]
  exact hr.2.trans_lt hd.2

private theorem joint_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun p : ℂ × ℝ => Complex.exp (-(t:ℂ)*p.2) * B p.1 p.2)
      (U ×ˢ Icc (0:ℝ) d) :=
  ContinuousOn.mul (by fun_prop)
    (hB.continuous.comp (f := fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) (by fun_prop)
      (fun _ hp => ⟨hp.1,real_ball hd hp.2⟩))

private theorem int_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hw : w ∈ U) :
    IntegrableOn (fun y : ℝ => Complex.exp (-(t:ℂ)*y) * B w y) (Ioc 0 d) :=
  (((joint_LT hB t hd).comp (f := fun y : ℝ => (w,y)) (by fun_prop)
    (fun _ hy => ⟨hw,hy⟩)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private theorem deriv_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hw : w ∈ U) :
    HasDerivAt (fun z => LT t d (B z))
      (LT t d (fun y => deriv (fun z => B z y) w)) w := by
  let G := fun z y => deriv (fun x => B x y) z
  have hg : Regular U (ball (0:ℂ) 1) G := hB.swap.deriv.swap
  obtain ⟨ρ,hρ,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hB.first.mem_nhds hw)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn
    ((joint_LT hg t hd).mono (Set.prod_mono hs Subset.rfl))
  simp_rw [LT,intervalIntegral.integral_of_le hd.1.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (y : ℝ) => Complex.exp (-(t:ℂ)*y) * B z y)
    (F' := fun z (y : ℝ) => Complex.exp (-(t:ℂ)*y) * G z y)
    (bound := fun _ => K) (closedBall_mem_nhds w hρ)
    (Eventually.mono (hB.first.mem_nhds hw) (fun _ hz => (int_LT hB t hd hz).aestronglyMeasurable))
    (int_LT hB t hd hw) (int_LT hg t hd hw).aestronglyMeasurable
    ?_ (integrableOn_const (by finiteness)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact fun z hz => hK (z,y) ⟨hz,Ioc_subset_Icc_self hy⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    intro z hz
    have ha := hB.left _ (real_ball hd (Ioc_subset_Icc_self hy)) z (hs hz)
    exact ha.differentiableAt.hasDerivAt.const_mul _

/-- `lem:cal`. A truncated Laplace transform is holomorphic in the
trial cutoff throughout its original parameter domain. -/
theorem Regular.analytic_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) :
    AnalyticOnNhd ℂ (fun w => LT t d (B w)) U := by
  apply DifferentiableOn.analyticOnNhd _ hB.first
  intro w hw
  exact (deriv_LT hB t hd hw).differentiableAt.differentiableWithinAt

private theorem iterated_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hw : w ∈ U) (j : ℕ) :
    iteratedDeriv j (fun z => LT t d (B z)) w =
      LT t d (fun y => iteratedDeriv j (fun z => B z y) w) := by
  induction j generalizing w with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have hj := (hB.swap.iterated j).swap
    have he : iteratedDeriv j (fun z => LT t d (B z)) =ᶠ[𝓝 w]
        (fun v => LT t d (fun y => iteratedDeriv j (fun z => B z y) v)) :=
      Eventually.mono (hB.first.mem_nhds hw) (fun _ hv => ih hv)
    simp only [iteratedDeriv_succ]
    exact he.deriv_eq.trans (deriv_LT hj t hd hw).deriv

/-- `lem:cal`. Coefficient extraction commutes with the truncated transform
at any order and any interior center. -/
theorem Regular.coeff_LT (hB : Regular U (ball (0:ℂ) 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hw : w ∈ U) (j : ℕ) :
    Singularity.coeff (fun z => LT t d (B z)) w j =
      LT t d (fun y => Singularity.coeff (fun z => B z y) w j) := by
  unfold Singularity.coeff
  rw [iterated_LT hB t hd hw]
  simp_rw [LT, ← mul_div_assoc, intervalIntegral.integral_div]

end CLRT.Laplace
