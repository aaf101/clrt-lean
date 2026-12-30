module

public import CLRT.ABCAnalyticPower
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-part regularity in the exponent and remaining parameters of
`eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Kummer
namespace CLRT.ABC

variable {v R : ℝ} {X : Type*} [TopologicalSpace X] {D : Set X}
  {f : X → ℂ → ℂ} {a : X → ℂ}

private def quotient (g : ℂ → ℂ) (x : ℝ) := (g x-g 0)/(x:ℂ)

private theorem normalized (s : ℂ) (hv : 0 < v) (g : ℂ → ℂ) :
    finitePart s v (fun x => g x) =
      (∫ x in Ioc (0:ℝ) v, (x:ℂ)^s * quotient g x) + (v:ℂ)^s*g 0/s := by
  simp only [finitePart,Complex.ofReal_zero,intervalIntegral.integral_of_le hv.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only [quotient]
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),Complex.cpow_one]
  ring

private theorem real_sub (hR : v < R) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) v) :
    (x:ℂ) ∈ ball (0:ℂ) R := by
  rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]
  exact hx.2.trans_lt hR

private theorem quotient_bound (hv : 0 < v) (hR : v < R) (hD : IsCompact D)
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ closedBall (0:ℂ) R))
    (ha : ∀ z ∈ D, AnalyticOnNhd ℂ (f z) (closedBall (0:ℂ) R)) :
    ∃ B : ℝ, ∀ z ∈ D, ∀ x ∈ Ioc (0:ℝ) v, ‖quotient (f z) x‖ ≤ B := by
  obtain ⟨M,hM⟩ := (hD.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨2*M/R,?_⟩
  intro z hz x hx
  have hm : MapsTo (f z) (ball (0:ℂ) R) (closedBall (f z 0) (2*M)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM (z,y) ⟨hz,ball_subset_closedBall hy⟩)
      (hM (z,0) ⟨hz,mem_closedBall_self (hv.trans hR).le⟩))
  have he := Complex.norm_dslope_le_div_of_mapsTo_ball
    ((ha z hz).differentiableOn.mono ball_subset_closedBall) hm (real_sub hR hx)
  rwa [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),slope_def_field,sub_zero] at he

private theorem quotient_continuous {g : ℂ → ℂ} (hR : v < R)
    (hg : ContinuousOn g (closedBall (0:ℂ) R)) :
    ContinuousOn (quotient g) (Ioc (0:ℝ) v) :=
  ((hg.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => ball_subset_closedBall (real_sub hR hx))).sub continuousOn_const).div
      Complex.continuous_ofReal.continuousOn (fun _ hx => Complex.ofReal_ne_zero.mpr hx.1.ne')

/-- `eq:ABC`. A compact parameter family with varying exponent and jointly
continuous analytic factors has continuous finite parts. -/
theorem finite_continuousOn [FirstCountableTopology X] (hv : 0 < v) (hR : v < R)
    (hD : IsCompact D) (ha : ContinuousOn a D)
    (hs : ∀ z ∈ D, -1 < (a z).re) (hn : ∀ z ∈ D, a z ≠ 0)
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ closedBall (0:ℂ) R))
    (hf : ∀ z ∈ D, AnalyticOnNhd ℂ (f z) (closedBall (0:ℂ) R)) :
    ContinuousOn (fun z => finitePart (a z) v (fun x => f z x)) D := by
  have hzero : ContinuousOn (fun z => f z 0) D :=
    hc.comp (f := fun z => (z,0)) (by fun_prop)
      (fun _ hz => ⟨hz,mem_closedBall_self (hv.trans hR).le⟩)
  have hq : ContinuousOn (Function.uncurry (fun z => quotient (f z))) (D ×ˢ Ioc (0:ℝ) v) := by
    have h₁ := hc.comp (s := D ×ˢ Ioc (0:ℝ) v)
      (f := fun p : X × ℝ => (p.1,(p.2:ℂ))) (by fun_prop)
      (fun _ hp => ⟨hp.1,ball_subset_closedBall (real_sub hR hp.2)⟩)
    exact (h₁.sub (hzero.comp continuousOn_fst (fun _ hp => hp.1))).div
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
      (fun _ hp => Complex.ofReal_ne_zero.mpr hp.2.1.ne')
  simp_rw [normalized _ hv]
  refine (power_continuousOn hD ha hs hq (quotient_bound hv hR hD hc hf)).add ?_
  exact ((continuousOn_const.cpow ha
    (fun _ _ => Complex.ofReal_mem_slitPlane.mpr hv)).mul hzero).div ha hn

/-- `eq:ABC`. Removing the value at the singular endpoint gives a
uniformly bounded quotient on compact subsets in the scale. -/
theorem finite_analytic {V : Set ℂ} {a : ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hv : 0 < v) (hR : v < R) (ho : IsOpen V) (ha : AnalyticOnNhd ℂ a V)
    (hs : ∀ z ∈ V, -1 < (a z).re) (hn : ∀ z ∈ V, a z ≠ 0)
    (hc : ContinuousOn (Function.uncurry f) (V ×ˢ closedBall (0:ℂ) R))
    (hf : ∀ z ∈ V, AnalyticOnNhd ℂ (f z) (closedBall (0:ℂ) R))
    (hg : ∀ x ∈ Icc (0:ℝ) v, AnalyticOnNhd ℂ (fun z => f z x) V) :
    AnalyticOnNhd ℂ (fun z => finitePart (a z) v (fun x => f z x)) V := by
  have hzero : AnalyticOnNhd ℂ (fun z => f z 0) V := by
    simpa only [Complex.ofReal_zero] using hg 0 (left_mem_Icc.mpr hv.le)
  have hq (x : ℝ) (hx : x ∈ Ioc 0 v) :
      AnalyticOnNhd ℂ (fun z => quotient (f z) x) V :=
    ((hg x (Ioc_subset_Icc_self hx)).sub hzero).div_const
  simp_rw [normalized _ hv]
  refine (power_analytic (f := fun z => quotient (f z)) ho ha hs
    (fun _ hz => quotient_continuous hR (hf _ hz).continuousOn) hq ?_).add ?_
  · intro K hK hsub
    exact quotient_bound hv hR hK (hc.mono (Set.prod_mono hsub Subset.rfl))
      (fun _ hz => hf _ (hsub hz))
  · intro z hz
    exact ((analyticAt_const.cpow (ha z hz)
      (Complex.ofReal_mem_slitPlane.mpr hv)).mul (hzero z hz)).div (ha z hz) (hn z hz)

end CLRT.ABC
