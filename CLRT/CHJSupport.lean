module

public import CLRT.CHJSupportConvex
public import CLRT.CHJConvergenceBoundary
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full limiting score distribution above the lower endpoint in `sec:chjproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CHJ
open Real

open ProbabilityTheory Inversion Conditional Calibration

variable {k n : ℕ} {δ R h q : ℝ}


def scoreCDF (t : Fin k → ℝ) (h : ℝ) := (gaussian 0).real {s | limitScore (s,t) ≤ h}

private theorem calibrate_at (n : ℕ) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) :
    ∃ α ∈ Ioo (0:ℝ) 1, knownCritical n α q = c ∧
      M (chiCalibration n) c (q+c) = 1-α := by
  let P := chiCalibration n
  have hu : M P c (q+c) < 1 :=
    (below_marginal P hc (add_pos_of_nonneg_of_pos hq hc)).trans_le
      ((measureReal_mono (μ:=chiSqLaw 1) (subset_univ _)).trans_eq probReal_univ)
  have hl : 0 < M P c (q+c) := by
    have h₁ := half_pos hc
    refine lt_of_le_of_lt ?_ (strict_calibration P hq h₁ hc (half_lt_self hc))
    dsimp only
    rw [M_eq_probability P (μ:=chiSqLaw 1) (fun _ => rfl) h₁]
    exact measureReal_nonneg
  let α := 1 - M P c (q+c)
  have ha : α ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hu,sub_lt_self _ hl⟩
  have he : M P c (q+c) = 1-α := (sub_sub_cancel 1 _).symm
  obtain ⟨hp,hh⟩ := cutoff_spec P ha hq
  refine ⟨α,ha,?_,he⟩
  rw [knownCritical,max_eq_left hq]
  exact (strict_calibration P hq).injOn hp hc (hh.trans he.symm)

theorem scoreCDF_eq (n : ℕ) (t : Fin (n+2) → ℝ) (hh : √(colSq t) < h) :
    scoreCDF t h = M (chiCalibration n) (h^2 - colSq t) (h^2) := by
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := (sqrt_nonneg _).trans hh.le
  obtain ⟨α,hα,he,hm⟩ := calibrate_at n hq (sub_pos.mpr ((sqrt_lt hq hp).mp hh))
  have hx : limitCut n α t = h := by rw [limitCut,he,sub_add_cancel,sqrt_sq hp]
  have hs : MeasurableSet {s | h < limitScore (s,t)} := by
    apply measurableSet_lt measurable_const
    unfold limitScore gramPlus colSq colDot; fun_prop
  rw [add_sub_cancel] at hm
  rw [scoreCDF,show {s | limitScore (s,t) ≤ h} = {s | h < limitScore (s,t)}ᶜ by
    ext s; simp, probReal_compl_eq_one_sub hs,hm,←hx, limit_tail n hα]

theorem scoreCDF_strict (n : ℕ) (t : Fin (n+2) → ℝ) :
    StrictMonoOn (scoreCDF t) (Ioi (√(colSq t))) := by
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro x hx y hy hxy
  have hx' := (sqrt_nonneg _).trans (le_of_lt hx)
  have hy' := hx'.trans hxy.le
  rw [scoreCDF_eq n t hx,scoreCDF_eq n t hy]
  have hu := strict_calibration (chiCalibration n) hq
    (sub_pos.mpr ((sqrt_lt hq hx').mp hx)) (sub_pos.mpr ((sqrt_lt hq hy').mp hy))
    (sub_lt_sub_right ((sq_lt_sq₀ hx' hy').mpr hxy) _)
  simpa only [add_sub_cancel] using hu

theorem scoreCDF_continuous (n : ℕ) (t : Fin (n+2) → ℝ) :
    ContinuousOn (scoreCDF t) (Ioi (√(colSq t))) := by
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : Continuous (fun x : ℝ => x^2-colSq t) := by fun_prop
  apply ((continuous_calibration (chiCalibration n) hq).comp hg.continuousOn
    (fun _ h => sub_pos.mpr ((sqrt_lt hq ((sqrt_nonneg _).trans (le_of_lt h))).mp h))).congr
  intro x hx
  simp only [scoreCDF_eq n t hx,Function.comp_def,add_sub_cancel]

end CLRT.CHJ
