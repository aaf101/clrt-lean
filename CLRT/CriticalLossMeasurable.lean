module

public import CLRT.CriticalLossBounds
public import CLRT.CriticalSplit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

theorem critical_Ji_measurable {X : Type*} [MeasurableSpace X] {P x : X → ℝ}
    (hw : Solution U F s w 1 D ν ε) (hz : z ∈ U) (hd : 0 ≤ D)
    (i : ℕ) (hP : Measurable P) (hx : Measurable x) :
    Measurable (fun u => Ji s w ν D z i (P u) (x u)) := by
  let clip := fun ξ : ℝ => max 0 (min D ξ)
  have hclip (ξ : ℝ) : clip ξ ∈ Icc 0 D :=
    ⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩
  have hm (m : ℕ) : Measurable (fun p : X × ℝ => w z m (clip p.2)) :=
    ((hw.cont z hz m).comp_continuous (f := clip)
      (by unfold clip; fun_prop) hclip).measurable.comp measurable_snd
  have ha : Measurable (fun p : X × ℝ => A s w z (clip p.2) (x p.1)) := by
    unfold A Kummer.amplitude
    exact Measurable.mul (by fun_prop) (Measurable.tsum fun j => (hm j).mul (by fun_prop))
  have hi : Measurable (fun p : X × ℝ =>
      (p.2:ℂ)^(exponent ν z-1) * A s w z (clip p.2) (x p.1) * (z-p.2)^i *
        Complex.exp ((z-p.2)*P p.1)) :=
    ((Measurable.mul (by fun_prop) ha).mul (by fun_prop)).mul (by fun_prop)
  simp only [Ji,intervalIntegral.integral_of_le hd]
  convert (hi.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) D))).measurable using 1
  funext u
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ hξ
  simp only [clip,min_eq_right hξ.2,max_eq_right hξ.1.le]

theorem lossAngle_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (σ : ℝ)
    (hw : Solution U F s w 1 D ν ε) (hz : z ∈ U) (hd : 0 ≤ D) :
    Measurable (fun p : LossBase (n+2) × ℝ =>
      lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ p.1 z p.2) := by
  have hm : Measurable (fun p : LossBase (n+2) × ℝ => (p.1.1,p.2,p.1.2)) := by fun_prop
  exact ((lossFactor_measurable n hα ψ i).comp hm).complex_ofReal.mul
    (critical_Ji_measurable hw hz hd i ((lossPhase_measurable n hα i σ).comp hm)
      measurable_snd)

theorem lossAngle_analytic (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (σ : ℝ)
    (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : ∀ z ∈ U, D < z.re) (p : LossBase (n+2)) (hx : x ∈ Icc (0:ℝ) v) :
    AnalyticOnNhd ℂ (fun z => lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ p z x) U :=
  fun z hz => analyticAt_const.mul (Ji_analytic_lag (Or.inr ⟨rfl,rfl,h⟩ : LagBranch U s 1 1)
    hw hd hν hv he hr i (lossPhase n α i σ (p.1,x,p.2)) hx z hz)

def LossNear (U : Set ℂ) (s : ℂ → ℂ) (η : ℝ) (z : ℂ) : Prop :=
  z ∈ U ∧ 1/2 ≤ z.re ∧ z.re ≤ 1+η/8 ∧ ‖z‖ ≤ 2 ∧ -9/8 ≤ (s z).re

theorem lossNear_nhds (h : CriticalBranch U s) (hη : 0 < η) :
    ∀ᶠ z : ℂ in 𝓝 1, LossNear U s η z := by
  have hr := Complex.continuous_re.continuousAt (x := (1:ℂ))
  have hs := (h.analytic 1 h.contains).continuousAt
  exact Eventually.and (h.opened.mem_nhds h.contains) (Eventually.and
    (hr.eventually (le_mem_nhds (by norm_num))) (Eventually.and
    (hr.eventually (ge_mem_nhds (by simp;linarith))) (Eventually.and
    (continuous_norm.continuousAt.eventually (ge_mem_nhds (by norm_num)))
    ((Complex.continuous_re.continuousAt.comp hs).eventually
      (le_mem_nhds (by simp [h.base];norm_num))))))

def lossEnvelope (K a : ℝ) (p : LossBase k) :=
  K * ((1+colSq p.1.1+colSq p.1.2)^3 * Real.exp (a*(colSq p.1.1+colSq p.1.2)/2))

theorem lossEnvelope_integrable (k : ℕ) (K : ℝ) {a : ℝ} (ha : a < 1) :
    Integrable (lossEnvelope (k := k) K a) (lossBaseLaw k) :=
  ((poly_exp_cols_integrable (k := k) ha 3).const_mul K).comp_fst
    ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))

def lossDiff (s : ℂ → ℂ) (f : LossBase k → ℂ → ℝ → ℂ) (z : ℂ) (p : LossBase k × ℝ) :=
  (p.2:ℂ)^(s z) * (f p.1 z p.2 - f p.1 z 0)

theorem lossDiff_measurable {f : LossBase k → ℂ → ℝ → ℂ}
    (hm : Measurable (fun p : LossBase k × ℝ => f p.1 z p.2)) :
    Measurable (lossDiff s f z) :=
  Measurable.mul (by fun_prop)
    (hm.sub (hm.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ))))))

end CLRT.ABC

