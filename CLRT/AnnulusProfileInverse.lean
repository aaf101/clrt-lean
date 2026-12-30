module

public import CLRT.AnnulusProfileClip
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The critical profile inverse in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

theorem profile_zero (h : ∀ t ≤ (1:ℝ), U t = 0) (hx : x ≤ 1) :
    profile ν U x = 0 := by
  have eq : EqOn (fun t => t^(ν-1)*U t) (fun _ => (0:ℝ)) (uIcc 0 x) := by
    intro t ht
    simp only [h t (by rcases mem_uIcc.mp ht with hl|hl <;> linarith),mul_zero]
  simp [profile, intervalIntegral.integral_congr eq]


private theorem prim_deriv (h : Continuous U) (ν : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∫ v in (0:ℝ)..y, v^(ν-1) * U v) (x^(ν-1)*U x) x := by
  have hc : Continuous (fun v => v^(ν-1)*U v) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt


/-- The inverse formula in `sec:rapid` preserves smoothness through the left endpoint. -/
theorem profile_smooth (h : ContDiff ℝ ∞ U) (h₀ : ∀ t ≤ (1:ℝ), U t = 0) :
    ContDiff ℝ ∞ (profile ν U) := by
  have hd := prim_deriv h.continuous ν
  have hc : ContDiff ℝ ∞ (fun y => ∫ v in (0:ℝ)..y, v^(ν-1) * U v) := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun y => (hd y).differentiableAt, ?_⟩
    rw [show deriv (fun y => ∫ v in (0:ℝ)..y, v^(ν-1) * U v) =
      fun y => y^(ν-1)*U y from funext fun y => (hd y).deriv]
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge x 1 with hx|hx
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy using profile_zero h₀ hy.le
  · exact ((contDiffAt_id.pow ν).inv (by change x^ν ≠ 0; positivity)).mul hc.contDiffAt


/-- The displayed profile formula in `sec:rapid` cancels the current coefficient. -/
theorem L_profile (hν : 0 < ν) (hc : Continuous U) (hx : 0 < x) :
    L ν (profile ν U) x = -U x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν.ne'
  have h := (((hasDerivAt_id' x).pow (n+1)).inv
    (show x^(n+1) ≠ 0 by positivity)).mul (prim_deriv hc (n+1) x)
  rw [L, show deriv (profile (n+1) U) x = _ from h.deriv]
  simp only [profile, Pi.inv_apply, Pi.pow_apply, Nat.succ_sub_one]
  simp only [pow_succ]
  field_simp
  ring


theorem bump_left (x : ℝ) (hx : x ≤ 1) : bump x = 0 :=
  bump_zero fun h => hx.not_gt h.1

theorem bump_integral_pos (ν : ℕ) (hx : 1 < x) :
    0 < ∫ v in (0:ℝ)..x, v^(ν-1)*bump v := by
  obtain ⟨u,hu,hv⟩ := exists_between (lt_min hx (show (1:ℝ)<2 by norm_num))
  have h₁ := lt_min_iff.mp hv
  have h₂ : 0 < u := by linarith
  exact intervalIntegral.integral_pos (by linarith)
    (((continuous_id.pow (ν-1)).mul bump_smooth.continuous).continuousOn)
    (fun v hv => mul_nonneg (pow_nonneg hv.1.le _) (bump_nonneg _))
    ⟨u,⟨h₂.le,h₁.1.le⟩,mul_pos (pow_pos h₂ _) (bump_pos ⟨hu,h₁.2⟩)⟩


theorem profile_bump_pos (ν : ℕ) (hx : 1 < x) : 0 < profile ν bump x :=
  mul_pos (by positivity) (bump_integral_pos ν hx)

theorem profile_bump_nonneg (ν : ℕ) (x : ℝ) : 0 ≤ profile ν bump x := by
  rcases le_or_gt x 1 with hx|hx
  · rw [profile_zero bump_left hx]
  · exact (profile_bump_pos ν hx).le


/-- The leading profile of `sec:rapid` is exactly a power beyond the annulus. -/
theorem profile_bump_tail (ν : ℕ) (hx : 2 ≤ x) :
    profile ν bump x = (x^ν)⁻¹ * ∫ v in (0:ℝ)..2, v^(ν-1)*bump v := by
  have hc : Continuous (fun v => v^(ν-1)*bump v) :=
    (continuous_id.pow _).mul bump_smooth.continuous
  have eq : EqOn (fun v => v^(ν-1)*bump v) (fun _ => (0:ℝ)) (uIcc 2 x) := by
    rw [uIcc_of_le hx]
    intro t ht
    simp only [bump_zero (x:=t) (fun h => ht.1.not_gt h.2),mul_zero]
  rw [profile, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 2) (hc.intervalIntegrable _ x), intervalIntegral.integral_congr eq]
  simp

end CLRT.Annulus

