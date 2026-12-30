module

public import CLRT.CriticalBoundaryTaylor
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform estimates near the removable angular singularity in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {l : ℂ} {B q c y d v r x : ℝ}

private theorem cosh_real_norm (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cosh,norm_div,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
  rw [mul_two]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Complex.norm_exp _).le.trans (Real.exp_le_exp.mpr (Complex.re_le_norm _))
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (-z)).trans_eq (norm_neg _))

private theorem J_real_bound (hl : ‖l‖ ≤ 2) (hl' : 1/2 ≤ l.re)
    (hq : 0 ≤ q) (hy : y ∈ Icc (0:ℝ) B) (hd : 0 ≤ d) (hx : x ∈ Icc (0:ℝ) (1/8)) :
    ‖J l q y d x‖ ≤ Real.exp (l.re*q/2 + 5*B + d/8) := by
  have hm : x*(1-x)*q*y ≤ x*q*B := by
    have hp := hx.1
    have hq' : 0 ≤ 1-x := by linarith [hx.2]
    have hn := hy.1
    calc
      _ ≤ x*1*q*B := by gcongr; exact sub_le_self _ hp; exact hy.2
      _ = _ := by ring
  have ht : 2*Real.sqrt (x*(1-x)*q*y) ≤ x*q/4 + 4*B := by
    have h := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul (mul_nonneg hx.1 hq)] at h
    have hp := Real.sq_sqrt (mul_nonneg hx.1 hq)
    have hu := Real.sq_sqrt (hy.1.trans hy.2)
    nlinarith [sq_nonneg (Real.sqrt (x*q) - 4*Real.sqrt B)]
  rw [J,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left (cosh_real_norm _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have ha := (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)).trans ht
  have hb := (Complex.re_le_norm l).trans hl
  have hc := mul_le_mul hb hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := mul_le_mul_of_nonneg_right hl' (mul_nonneg hx.1 hq)
  have h₂ := mul_le_mul_of_nonneg_right hc (add_nonneg hy.1 hd)
  linarith only [ha,h₁,h₂,hy.1,hy.2]

private theorem second_quotient {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R)) (h₀ : g 0 = 0)
    (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖g z‖ ≤ M) :
    ‖deriv g 0‖ ≤ M/R ∧ ∀ x ∈ Ioc (0:ℝ) (R/2),
      ‖(g x / (x:ℂ) - deriv g 0)/(x:ℂ)‖ ≤ (2*M/R)/R := by
  have hm : MapsTo g (ball (0:ℂ) R) (closedBall (g 0) M) := by
    intro z hz
    rw [mem_closedBall,h₀,dist_zero_right]
    exact hb z (ball_subset_closedBall hz)
  have hd {z : ℂ} (hz : z ∈ ball (0:ℂ) R) := Complex.norm_dslope_le_div_of_mapsTo_ball
    (ha.differentiableOn.mono ball_subset_closedBall) hm hz
  have hz := hd (mem_ball_self hR)
  refine ⟨by rwa [dslope_same] at hz,?_⟩
  have hm' : MapsTo (dslope g 0) (ball (0:ℂ) R)
      (closedBall (dslope g 0 0) (2*M/R)) := by
    intro z hz'
    rw [mem_closedBall,dist_eq_norm,two_mul,add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hd hz') hz)
  intro x hx
  have hx' : (x:ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]
    linarith [hx.2]
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball
    ((ha.dslope 0).differentiableOn.mono ball_subset_closedBall) hm' hx'
  simpa only [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),dslope_same,
    slope_def_field,h₀,sub_zero] using h

private def angularDiff (l : ℂ) (q c d : ℝ) (z : ℂ) :=
  angularJ l q (Y c q d) d z - angularJ l q c 0 z

private theorem diff_deriv (l : ℂ) (hq : 0 ≤ q) (hc : 0 ≤ c) (d : ℝ) :
    HasDerivAt (angularDiff l q c d) (boundarySlope l q c d 0) 0 := by
  have h := (angularJ_zero_deriv l hq (show 0 ≤ Y c q d from le_max_left _ _) d).sub
    (angularJ_zero_deriv l hq hc 0)
  rw [boundarySlope_zero]
  convert h using 1
  · rfl
  · push_cast
    ring

private theorem diff_zero (l : ℂ) (q c d : ℝ) : angularDiff l q c d 0 = 0 := by
  have hz := angularJ_real l q (Y c q d) d (left_mem_Icc.mpr zero_le_one)
  have hz' := angularJ_real l q c 0 (left_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_zero,J_zero] at hz hz'
  rw [angularDiff,hz,hz',sub_self]

private theorem combined_bounds {g : ℂ → ℂ} {K R : ℝ} (hK : 0 < K)
    (hR : R ∈ Ioc (0:ℝ) v) (ha : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R))
    (h₀ : g 0 = 0) (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖g z‖ ≤ K)
    (hc : ∀ x ∈ Ioc (0:ℝ) v, ‖g x‖ ≤ K) :
    ‖deriv g 0‖ ≤ K/R ∧ ∀ x ∈ Ioc (0:ℝ) v,
      ‖(g x / (x:ℂ) - deriv g 0)/(x:ℂ)‖ ≤ 6*K/R/R := by
  obtain ⟨h₁,h₂⟩ := second_quotient hR.1 ha h₀ hb
  refine ⟨h₁,?_⟩
  intro x hx
  have hR' := hR.1
  rcases le_total x (R/2) with hu|hu
  · exact (h₂ x ⟨hx.1,hu⟩).trans (by gcongr; norm_num)
  rw [norm_div,Complex.norm_of_nonneg hx.1.le]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hx.1.le).trans ?_
  rw [norm_div,Complex.norm_of_nonneg hx.1.le]
  refine (div_le_div₀ (by positivity) (add_le_add
    (div_le_div₀ hK.le (hc x hx) (by positivity) hu) h₁) (by positivity) hu).trans_eq ?_
  ring

theorem angular_diff_bound {K ρ : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : ℂ → ℂ), AnalyticOnNhd ℂ a (closedBall 0 v) →
      (∀ z ∈ closedBall (0:ℂ) v, ‖a z‖ ≤ K) →
      ∀ l : ℂ, ‖l‖ ≤ 2 → 1/2 ≤ l.re → ∀ q c d : ℝ, 0 ≤ q → c ∈ Icc 0 B → 0 ≤ d →
      let E := M * Real.exp (l.re*q/2 + ρ*q + d/8)
      ‖a 0 * boundarySlope l q c d 0‖ ≤ E ∧ ∀ x ∈ Ioc (0:ℝ) v,
        ‖(a x * boundarySlope l q c d x - a 0 * boundarySlope l q c d 0)/(x:ℂ)‖ ≤ E := by
  let R := min v (ρ/(1+8*B))
  have hR : 0 < R := lt_min hv.1 (by positivity)
  have hrv : R ≤ v := min_le_left _ _
  have hr := hrv.trans hv.2
  have hρ' : (1+8*B)*R ≤ ρ := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let N := K*(2*Real.exp (5*B))
  have hN : 0 < N := by unfold N; positivity
  refine ⟨max (N/R) (6*N/R/R),by positivity,?_⟩
  intro a ha hb l hl hl' q c d hq hc hd E
  have hy : Y c q d ∈ Icc (0:ℝ) B :=
    ⟨le_max_left _ _,max_le hB ((mul_le_of_le_one_right hc.1
      (sub_le_self _ (div_nonneg hd (add_nonneg hq hc.1)))).trans hc.2)⟩
  let g := fun z => a z * angularDiff l q c d z
  let e := Real.exp (l.re*q/2 + ρ*q + d/8)
  have he := Real.exp_pos (l.re*q/2 + ρ*q + d/8)
  have he₁ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) (y : ℝ) (hy : y ∈ Icc 0 B)
      (j : ℝ) (hj : j ∈ Icc 0 d) :
      ‖angularJ l q y j z‖ ≤ Real.exp (5*B)*e := by
    rw [mem_closedBall,dist_zero_right] at hz
    refine (angularJ_disk hl (hr.trans (by norm_num)) hz hq hy hj.1).trans ?_
    unfold e
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hρ' hq,mul_le_mul_of_nonneg_right hr hB,
      mul_le_mul_of_nonneg_right hr hj.1,hj.2,hB]
  have he₂ (x : ℝ) (hx : x ∈ Ioc (0:ℝ) v) (y : ℝ) (hy : y ∈ Icc 0 B)
      (j : ℝ) (hj : j ∈ Icc 0 d) :
      ‖angularJ l q y j x‖ ≤ Real.exp (5*B)*e := by
    have hx' : x ∈ Icc (0:ℝ) (1/8) := ⟨hx.1.le,hx.2.trans hv.2⟩
    rw [angularJ_real _ _ _ _ ⟨hx'.1,hx'.2.trans (by norm_num)⟩]
    refine (J_real_bound hl hl' hq hy hj.1 hx').trans ?_
    unfold e
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hρ.le hq,hj.2]
  have hg (z : ℂ) (hz : z ∈ closedBall (0:ℂ) v)
      (h : ∀ y ∈ Icc 0 B, ∀ j ∈ Icc 0 d, ‖angularJ l q y j z‖ ≤ Real.exp (5*B)*e) :
      ‖g z‖ ≤ N*e := by
    rw [show g z = _ from rfl,norm_mul,angularDiff]
    refine (mul_le_mul (hb z hz) ((norm_sub_le _ _).trans
      (add_le_add (h _ hy _ ⟨hd,le_rfl⟩) (h _ hc _ ⟨le_rfl,hd⟩))) (norm_nonneg _) hK.le).trans_eq ?_
    unfold N
    ring
  have hg' : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R) := fun z hz =>
    (ha _ (closedBall_subset_closedBall hrv hz)).mul
      ((angularJ_analytic (l := fun _ => l) (x := id) analyticAt_const analyticAt_id
        q (Y c q d) d).sub
        (angularJ_analytic (l := fun _ => l) (x := id) analyticAt_const analyticAt_id q c 0))
  obtain ⟨h₁,h₂⟩ := combined_bounds (mul_pos hN he) ⟨hR,hrv⟩ hg'
    (by simp [g,diff_zero])
    (fun _ hz => hg _ (closedBall_subset_closedBall hrv hz) (he₁ _ hz))
    (fun x hx => hg _ (by rw [mem_closedBall,dist_zero_right,
      Complex.norm_of_nonneg hx.1.le];exact hx.2) (he₂ x hx))
  have hdg : deriv g 0 = a 0 * boundarySlope l q c d 0 := by
    have ht := ((ha 0 (mem_closedBall_self hv.1.le)).differentiableAt.hasDerivAt.mul
      (diff_deriv l hq hc.1 d)).deriv
    rw [diff_zero,mul_zero,zero_add] at ht
    exact ht
  rw [hdg] at h₁
  refine ⟨h₁.trans ?_,?_⟩
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) he.le
  intro x hx
  have hm : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans (hv.2.trans (by norm_num))⟩
  have hu := h₂ x hx
  rw [hdg] at hu
  simp only [g,angularDiff,angularJ_real _ _ _ _ hm, boundarySlope,
    ite_eq_right hx.1.ne',ite_true] at hu ⊢
  rw [← mul_div_assoc]
  refine hu.trans ?_
  rw [← mul_assoc,mul_div_right_comm,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) he.le

end CLRT.ABC
