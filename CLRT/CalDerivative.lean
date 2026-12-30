module

public import CLRT.CalDerivativePartials
public import CLRT.EllipsoidReal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analyticity and the actual derivative of the implicit critical value in `sec:calproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CalDerivative
open Real

open Calibration ProbabilityTheory

variable {n m : ℕ} {c X x y α q : ℝ}


private theorem analytic_sqrt (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  apply ((analyticAt_log hx).mul (analyticAt_const (v:=(1/2:ℝ)))).rexp.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]
  rfl

theorem M_analytic (n : ℕ) (hc : 0 < c) (hX : 0 < X) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => M (chiCalibration n) p.1 p.2) (c,X) := by
  let f := fun p : ℝ × ℝ => ((√p.1:ℂ),(√p.2:ℂ))
  have hf : AnalyticAt ℝ f (c,X) :=
    ((Complex.ofRealCLM.analyticAt _).comp ((analytic_sqrt hc).comp analyticAt_fst)).prod
      ((Complex.ofRealCLM.analyticAt _).comp ((analytic_sqrt hX).comp analyticAt_snd))
  have hg : AnalyticAt ℝ (ellipsoid n) (f (c,X)) := (ellipsoid_analytic n _).restrictScalars
  apply ((Complex.reCLM.analyticAt _).comp (hg.comp hf)).congr
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds hc) (Ioi_mem_nhds hX)] with p hp
  change (ellipsoid n ((√p.1:ℂ),(√p.2:ℂ))).re = _
  have hx : 0 < p.1 := hp.1
  have hy : 0 < p.2 := hp.2
  rw [ellipsoid_real n _ _ (sqrt_pos.mpr hx) (sqrt_pos.mpr hy),
    sq_sqrt hx.le,sq_sqrt hy.le,Complex.ofReal_re]

theorem M_differential (n : ℕ) (hc : 0 < c) (hX : 0 < X) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => M (chiCalibration n) p.1 p.2) L (c,X) ∧
      ∀ a b : ℝ, L (a,b) = Mc n c X * a + MX n c X * b := by
  let f := fun p : ℝ × ℝ => M (chiCalibration n) p.1 p.2
  let L := fderiv ℝ f (c,X)
  have hd : HasFDerivAt f L (c,X) := (M_analytic n hc hX).differentiableAt.hasFDerivAt
  have h₁ : L (1,0) = Mc n c X :=
    (hd.comp_hasDerivAt (l := f) c ((hasDerivAt_id' c).prodMk
      (hasDerivAt_const c X))).unique (partial_c n hc hX).1
  have h₂ : L (0,1) = MX n c X :=
    (hd.comp_hasDerivAt (l := f) X ((hasDerivAt_const X c).prodMk
      (hasDerivAt_id' X))).unique (partial_X n hc hX).1
  refine ⟨L,hd,?_⟩
  intro a b
  rw [show (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) by
    simp [Prod.smul_mk,Prod.mk_add_mk],map_add,map_smul,map_smul,h₁,h₂]
  simp only [smul_eq_mul,mul_comm]

theorem cutoff_deriv (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hq : 0 < q) :
    let c := knownCritical n α q
    let X := q + c
    HasDerivAt (knownCritical n α) (-MX n c X / (Mc n c X + MX n c X)) q ∧
      deriv (knownCritical n α) q ∈ Ioo (-1:ℝ) 0 := by
  rw [knownCritical,max_eq_left hq.le]
  let c := cutoff (chiCalibration n) α q
  let X := q + c
  have hc : 0 < c := (cutoff_spec (chiCalibration n) hα hq.le).1
  have hX : 0 < X := add_pos hq hc
  obtain ⟨L,hd,hL⟩ := M_differential n hc hX
  obtain ⟨ht,h₁,h₂⟩ := cutoff_derivative (chiCalibration n) hα hq hd hL
    (partial_c n hc hX).2 (partial_X n hc hX).2
  have hs : HasDerivAt (knownCritical n α) (-MX n c X / (Mc n c X + MX n c X)) q := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with t ht'
    rw [knownCritical,max_eq_left (le_of_lt ht')]
  refine ⟨hs,?_⟩
  rw [hs.deriv]
  exact ⟨h₁,h₂⟩

end CLRT.CalDerivative
