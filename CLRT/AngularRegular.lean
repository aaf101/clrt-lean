module

public import CLRT.AngularRegularKernel
public import CLRT.AngularAmplitude
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of finite parts over compact parameter sets for
`lem:angular` and `lem:flat`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
namespace CLRT.Kummer

variable {s : ℂ} {v R ε W : ℝ} {X : Type*} [TopologicalSpace X] {D : Set X}

private theorem increment_bound (hR : 0 < R) {f : ℂ → ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ f (closedBall (0:ℂ) R))
    (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M)
    {x : ℝ} (hx : 0 < x) (hxR : x < R) :
    ‖(x:ℂ)^(s-1) * (f x - f 0)‖ ≤ x^s.re * (2*M/R) := by
  have hm : MapsTo f (ball (0:ℂ) R) (closedBall (f 0) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hb z (ball_subset_closedBall hz), hb 0 (mem_closedBall_self hR.le)]
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball
    (ha.differentiableOn.mono ball_subset_closedBall) hm
    (show (x:ℂ) ∈ ball (0:ℂ) R by rwa [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.le])
  rw [← sub_smul_dslope,norm_mul,norm_smul,sub_zero,Complex.norm_of_nonneg hx.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re,Real.rpow_sub_one hx.ne',
    ← mul_assoc,div_mul_cancel₀ _ hx.ne']
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)

/-- `lem:flat`. A compact family of analytic factors gives continuous
finite parts. The same integrable bound controls the subtracted integrands
throughout the parameter set. -/
theorem finitePart_continuousOn [FirstCountableTopology X] (hD : IsCompact D)
    (hv : 0 < v) (hR : v < R) (hs : -1 < s.re) {f : X → ℂ → ℂ}
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ closedBall (0:ℂ) R))
    (ha : ∀ z ∈ D, AnalyticOnNhd ℂ (f z) (closedBall (0:ℂ) R)) :
    ContinuousOn (fun z => finitePart s v (fun x => f z x)) D := by
  obtain ⟨M,hM⟩ := (hD.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  have hR' := hv.trans hR
  have hzero : ContinuousOn (fun z => f z 0) D :=
    hc.comp (f := fun z => (z,0)) (by fun_prop) (fun _ hz =>
      ⟨hz,mem_closedBall_self hR'.le⟩)
  have hin {x : ℝ} (hx : x ∈ Ioc (0:ℝ) v) : (x:ℂ) ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.1.le]
    exact hx.2.trans hR.le
  simp only [finitePart,Complex.ofReal_zero,intervalIntegral.integral_of_le hv.le]
  refine ContinuousOn.add ?_ ((continuousOn_const.mul hzero).div_const _)
  apply continuousOn_of_dominated (bound := fun x : ℝ => x^s.re * (2*M/R))
  · intro z hz
    have hp : ContinuousOn (fun x : ℝ => (x:ℂ)^(s-1)) (Ioc 0 v) :=
      Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
        (fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx.1)
    have hf := (ha z hz).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => hin hx)
    exact (hp.mul (hf.sub continuousOn_const)).aestronglyMeasurable measurableSet_Ioc
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact increment_bound hR' (ha z hz) (fun y hy => hM (z,y) ⟨hz,hy⟩)
      hx.1 (hx.2.trans_lt hR)
  · exact (intervalIntegral.intervalIntegrable_rpow' hs).1.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have ht : ContinuousOn (fun z => f z x) D :=
      hc.comp (f := fun z => (z,(x:ℂ))) (by fun_prop) (fun _ hz => ⟨hz,hin hx⟩)
    exact continuousOn_const.mul (ht.sub hzero)

/-- `lem:flat`. The original angular integral is continuous in a compact
parameter family of complex scales, complex cutoffs, real statistics and
coordinatewise continuous weights, at fixed finite-part exponent. -/
theorem angularIntegral_continuousOn [FirstCountableTopology X]
    {l c : X → ℂ} {U : X → ℝ} {w : X → ℕ → ℂ}
    (hD : IsCompact D) (hv : 0 < v) (hε : v*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hs : ‖s+1/2‖ ≤ 1) (hs₀ : -1 < s.re)
    (hw : ∀ z ∈ D, ∀ m, ‖w z m‖ ≤ W*Real.exp (ε*m))
    (cl : ContinuousOn l D) (cc : ContinuousOn c D) (cu : ContinuousOn U D)
    (cw : ∀ m, ContinuousOn (fun z => w z m) D) :
    ContinuousOn (fun z => angularIntegral s (l z) (c z) (w z) v (U z)) D := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨R,hR,h⟩ := exists_between ((lt_div_iff₀ hp).mpr hε)
  have he := (lt_div_iff₀ hp).mp h
  obtain ⟨K,_,hK⟩ := amplitude_bound ε R W (hv.trans hR) he hW
  refine finitePart_continuousOn
    (f := fun z x => amplitude s (w z) x * kernel (l z) (c z) (U z) x)
    hD hv hR hs₀ ?_ ?_
  · have hm : MapsTo Prod.fst (D ×ˢ closedBall (0:ℂ) R) D := fun _ hz => hz.1
    have ha := amplitude_continuousOn (s := fun _ => s) (w := fun p => w p.1)
      (x := Prod.snd) (U := D ×ˢ closedBall (0:ℂ) R) (hv.trans hR) he hW
      (fun _ _ => hs) (fun _ hz => hw _ hz.1) (fun _ hz => hz.2) continuousOn_const
      (fun m => (cw m).comp continuousOn_fst hm) continuousOn_snd
    exact ha.mul (kernel_continuousOn (cl.comp continuousOn_fst hm)
      (cc.comp continuousOn_fst hm) (cu.comp continuousOn_fst hm) continuousOn_snd)
  · intro z hz x hx
    exact ((hK _ _ hs (hw z hz)).1 x hx).mul
      (kernel_analytic _ analyticAt_const analyticAt_const analyticAt_id)

/-- `lem:flat`. Continuity at all offsets on the moving real segment,
including both endpoints. -/
theorem angularIntegral_continuous {d : ℝ} {w : ℕ → ℝ → ℂ}
    (hv : 0 < v) (hε : v*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hs : ‖s+1/2‖ ≤ 1) (hs₀ : -1 < s.re)
    (hw : ∀ ξ ∈ Icc (0:ℝ) d, ∀ m, ‖w m ξ‖ ≤ W*Real.exp (ε*m))
    (cw : ∀ m, ContinuousOn (w m) (Icc (0:ℝ) d)) (L c : ℂ) (U : ℝ) :
    ContinuousOn (fun ξ : ℝ => angularIntegral s (L-ξ) c (fun m => w m ξ) v U)
      (Icc (0:ℝ) d) :=
  angularIntegral_continuousOn (l := fun ξ : ℝ => L-ξ) (c := fun _ => c) (U := fun _ => U)
    (w := fun ξ m => w m ξ) isCompact_Icc hv hε hW hs hs₀ hw (by fun_prop)
    continuousOn_const continuousOn_const cw

end CLRT.Kummer
