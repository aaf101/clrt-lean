module
public import CLRT.WideAverage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! One simple root on the full complex sector (`eq:calibration-large`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Wide
open Scale
variable {x r K A d t : ℝ} {w z : ℂ}

local notation "F" => radialCDF 0
variable {α : ℝ}

theorem first (n : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ∈ domain 1, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖M n X z - F z‖ ≤ C/‖X‖ := by
  obtain ⟨K,hK,h⟩ := expansion n hr
  have hc : Continuous (fun z : ℂ => ((n:ℂ)+1)*linear z) := by
    have hd := continuous_iff_continuousAt.mpr (fun z => (radialCDF_analytic 0 z).deriv.continuousAt)
    unfold linear; fun_prop
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K+|B|,by positivity,?_⟩
  intro X hX z hz
  have hx : 1 < ‖X‖ := hX.1
  have hp : 0 < ‖X‖ := by linarith
  let m := ((n:ℂ)+1)*linear z/X
  have he : ‖m‖ ≤ |B|/‖X‖ := by
    rw [show m = _ from rfl,norm_div]
    exact div_le_div_of_nonneg_right ((hb z (mem_closedBall_zero_iff.mpr hz)).trans
      (le_abs_self _)) hp.le
  rw [add_div]
  have ht := norm_sub_le (M n X z - (F z - m)) m
  rw [show M n X z - (F z - m) - m = M n X z - F z by ring] at ht
  exact ht.trans (add_le_add ((h X hp hX.2 z hz).trans
    (div_le_div_of_nonneg_left hK.le hp (by nlinarith))) he)

def equation (n : ℕ) (α x : ℝ) (X z : ℂ) := M n X (x+z) - (1-α)

theorem branch (n : ℕ) (hx : 0 < x) (hq : (chiSqLaw 1).real (Iic (x^2)) = 1-α) :
    ∃ R r L : ℝ, 1 < R ∧ 0 < r ∧ r < x ∧ 0 < L ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (domain R) ∧ ∀ X ∈ domain R,
        ‖g X‖ ≤ r/2 ∧ equation n α x X (g X) = 0 ∧ deriv (equation n α x X) (g X) ≠ 0 ∧
        (∀ z ∈ closedBall (0:ℂ) r, equation n α x X z = 0 → z = g X) ∧ ‖g X‖ ≤ L/‖X‖ := by
  obtain ⟨r,δ,hr,hrx,hδ,a,ha,hlin⟩ := window_linear hx hq
  obtain ⟨C,hC,h⟩ := first n (show 0 < x+2*r by positivity)
  let R := 2+C/δ
  have hR : 1 < R := by unfold R; linarith [div_pos hC hδ]
  have sub {X : ℂ} (hX : X ∈ domain R) : X ∈ domain 1 := ⟨hR.trans hX.1,hX.2⟩
  have hlin' (X : ℂ) (hX : X ∈ domain R) : ∀ z ∈ closedBall (0:ℂ) (2*r),
      ‖equation n α x X z / a - z‖ ≤ r/4 := by
    apply hlin
    intro z hz
    rw [equation,sub_sub_sub_cancel_right]
    have hl : R < ‖X‖ := hX.1
    refine (h X (sub hX) _ ?_).trans ?_
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg hx.le]
      exact add_le_add le_rfl (mem_closedBall_zero_iff.mp hz)
    · apply (div_le_iff₀ (by linarith : 0 < ‖X‖)).mpr
      rw [mul_comm,← div_le_iff₀ hδ]
      unfold R at hl; linarith
  have han (X : ℂ) (hX : X ∈ domain R) (z : ℂ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ => equation n α x p.1 p.2) (X,z) := by
    have hx' : 0 < X.re := lt_of_le_of_lt (by positivity) hX.2
    have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,(x:ℂ)+p.2)) (X,z) :=
      analyticAt_fst.prod (analyticAt_const.fun_add analyticAt_snd)
    exact ((analytic n hx' _).comp_of_eq hg rfl).fun_sub analyticAt_const
  have hd (X : ℂ) (hX : X ∈ domain R) (z : ℂ) :
      DifferentiableAt ℂ (equation n α x X) z :=
    ((han X hX z).comp_of_eq (show AnalyticAt ℂ (fun u : ℂ => (X,u)) z from
      analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hc (z : ℂ) : ContinuousOn (fun X => equation n α x X z) (domain R) := by
    intro X hX
    exact ((han X hX z).comp_of_eq (show AnalyticAt ℂ (fun u : ℂ => (u,z)) X from
      analyticAt_id.prod analyticAt_const) rfl).continuousAt.continuousWithinAt
  obtain ⟨g,hg,hu⟩ := MovingRoot.exists_branch_of_approx («F»:=equation n α x)
    (b:=fun _ => a) hr (fun _ _ => ha) (fun X hX z _ => hd X hX z)
      hlin' continuousOn_const (fun z _ => hc z)
  refine ⟨R,r,2*C/‖a‖,hR,hr,hrx,by positivity,g,MovingRoot.analytic_branch
    (H:=equation n α x) (domain_open _) hg (fun X hX => han X hX _)
    (fun X hX => (hu X hX).2.1) (fun X hX => (hu X hX).2.2.1),?_⟩
  intro X hX
  obtain ⟨hg',he,hne,huniq⟩ := hu X hX
  refine ⟨hg',he,hne,huniq,?_⟩
  have hd' := MovingRoot.deriv_bound_of_approx hr (fun z _ => hd X hX z) (hlin' X hX)
  have hh := MovingRoot.root_dist_le (fun z _ => hd X hX z) hd'
    (mem_closedBall_zero_iff.mpr (by linarith : ‖g X‖ ≤ r)) he (mem_closedBall_self hr.le)
  have hq' : F x = 1-α := by rw [radialCDF_real 0 hx,hq,Complex.ofReal_sub,Complex.ofReal_one]
  rw [dist_zero_right,equation,add_zero,← hq',norm_div] at hh
  refine hh.trans ?_
  rw [show (2*C/‖a‖)/‖X‖ = 2 * ((C/‖X‖) / ‖a‖) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h X (sub hX) _
    (by rw [Complex.norm_real,Real.norm_of_nonneg hx.le]; linarith)) (norm_nonneg a)) (by norm_num)

open scoped ComplexOrder in
theorem branch_real (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hx : 0 < x) (hq : (chiSqLaw 1).real (Iic (x^2)) = 1-α)
    {R : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : ∀ X ∈ domain R, ∀ z ∈ closedBall (0:ℂ) r, equation n α x X z = 0 → z = g X) :
    ∀ᶠ X : ℝ in atTop, (X:ℂ) ∈ domain R ∧ ((x:ℂ)+g X)^2 = (axisCut n α X : ℂ) := by
  have ht := (axisCut_limit n hα (sq_pos_of_pos hx) hq).sqrt
  rw [Real.sqrt_sq hx.le] at ht
  filter_upwards [axisCut_eventually n hα,eventually_gt_atTop 0,eventually_gt_atTop R,
    ht.eventually (ball_mem_nhds _ hr)] with X he hp hR hs
  have hx' : (X:ℂ) ∈ domain R := by
    simp only [domain,mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg hp.le,Complex.ofReal_re]
    exact ⟨hR,by linarith⟩
  refine ⟨hx',?_⟩
  let z := Real.sqrt (axisCut n α X)
  have hz : (z:ℂ) - x ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall_zero_iff,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact (mem_ball.mp hs).le
  have hz' : equation n α x X (z-x) = 0 := by
    rw [equation,M,add_sub_cancel,Complex.sqrt_of_nonneg (by exact_mod_cast hp.le),
      Complex.ofReal_re,ellipsoid_real n _ _ (Real.sqrt_pos.mpr he.1) (Real.sqrt_pos.mpr hp),
      Real.sq_sqrt hp.le,show z^2 = axisCut n α X from Real.sq_sqrt he.1.le,he.2.1,
      Complex.ofReal_sub,Complex.ofReal_one,sub_self]
  rw [← hg _ hx' _ hz hz',add_sub_cancel,← Complex.ofReal_pow,
    show z^2 = axisCut n α X from Real.sq_sqrt he.1.le]
end CLRT.Wide
