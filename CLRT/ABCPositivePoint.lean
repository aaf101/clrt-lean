module

public import CLRT.ABCPositiveDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise identity in the conditional loss representation in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {n : ℕ} {α L D ν v σ : ℝ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

/-- The sum over the two signs and two lag powers. -/
def four {X : Type*} (g : ℕ → ℝ → X → ℂ) (p : X) :=
  (g 1 1 p + g 1 (-1) p) + (g 2 1 p + g 2 (-1) p)

private theorem gap_substitution (f : ℝ → ℂ) (y Y : ℝ) :
    (∫ u in min y Y..max y Y, f u) =
      (↑|Y-y|:ℂ) * ∫ t in Ioc (0:ℝ) 1, f (min y Y + t*|Y-y|) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases h : |Y-y| = 0
  · have hy := sub_eq_zero.mp (abs_eq_zero.mp h)
    simp [hy]
  have hs := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun t => f (min y Y + t)) h
  rw [zero_mul,one_mul,intervalIntegral.integral_comp_add_left,add_zero,
    ← max_sub_min_eq_abs,add_sub_cancel] at hs
  rw [← Complex.real_smul,← max_sub_min_eq_abs,hs,smul_inv_smul₀]
  rw [max_sub_min_eq_abs]
  exact h

private theorem slope_path (l : ℂ) (q y d x : ℝ) :
    slope l q y d x = (x:ℂ)/2 * ∫ r in Ioc (0:ℝ) 1,
      l * symmPhase l q y d x 1 +
      (1-(x:ℂ))*q*l^2 * symmPhase l q y d x r := by
  have hc : Continuous (fun r => (1-(x:ℂ))*q*l^2 * symmPhase l q y d x r) := by
    unfold symmPhase phase
    fun_prop
  rw [slope,J_eq,integral_add (integrable_const _) (hc.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self),integral_const_mul ((1-(x:ℂ))*q*l^2),
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const,
    intervalIntegral.integral_of_le zero_le_one]
  simp

/-- In `eq:ABC`, integrate the derivative along the straight path on the gap and
use the integral formula for sinh divided by its argument. This removes the
apparent angular singularity even at the truncated boundary. -/
theorem diffTerm_path (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν : ℝ) (z : ℂ)
    (p : Columns (n+2)) (ξ : ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    diffTerm ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z)
      (yBound n α) dStat yStat dStat (ξ,x,p) =
      ∫ t in Ioc (0:ℝ) 1, ∫ r in Ioc (0:ℝ) 1,
        four (lossAtom n hα ψ s w ν z) ((p,x,t,r),ξ) := by
  have hg := data_gain n hα ψ p (z-ξ) (Ioc_subset_Icc_self hx)
  change _ * (J _ _ (yBound n α p) _ _ - _) = _ * ∫ u in
    min (yStat p) (yBound n α p)..max (yStat p) (yBound n α p), _ at hg
  simp only [diffTerm]
  rw [mul_assoc,hg,gap_substitution,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [slope_path,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  simp only [factor, four, lossAtom, lossFactor, lossPhase, pathPhase, yPath,
    A, symmPhase, Complex.cpow_sub _ _ hx', Complex.cpow_one, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
    ite_true, one_mul, neg_one_mul, show (2:ℕ) ≠ 1 by decide, ite_false]
  field_simp
  ring

end CLRT.ABC
