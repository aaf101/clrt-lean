module

public import CLRT.FavorOuterEnvelope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating conditional lower bounds for the directional test in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor.Outer
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open Conditional Reserve.Shell

variable {c C z L D : ℝ} {u : Fin (n+2) → ℝ}

variable {f : ℝ → ℝ}

private theorem noise_band (ha : 0 < a) (hab : a ≤ 3*b) (hu : colSq u = 1)
    {w : Fin (n+2) → ℝ} (hw : colSq w ≤ b^2/4) :
    √(colSq (b • u+w)) ∈ Icc (b/2) (2*b) := by
  have hb : 0 < b := by linarith
  have h₁ := (Oracle.length_good b hb.ne' u w hu hw).2
  have h₂ : colSq (b • u+w) ≤ 2*colSq (b • u)+2*colSq w := by
    simp only [colSq,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg ((b • u) i-w i)])
  rw [colSq_smul,hu] at h₂
  exact ⟨le_sqrt_of_sq_le (by linarith only [h₁]),
    sqrt_le_iff.mpr ⟨by positivity,by linarith only [hw,h₂,sq_nonneg b]⟩⟩

/-- A target gain can vanish, or can be retained on the central shells. -/
def Target (a b c z L : ℝ) (u : Fin (n+2) → ℝ) (D : ℝ) : Prop :=
  D ≤ 2*c*z*a^2*cosh (a*z) ∧
  (D = 0 ∨ (2*L ≤ b ∧ ∀ t ∈ Icc (b/2) (2*b),
    D ≤ a*sinh (a*z) * (c*P n t (u 0)/t^2)))

private theorem conditional_lower (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) (hL : 2 ≤ L)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a ≤ 3*b) (hu : colSq u = 1)
    (h₀ : ∀ t ∈ Ico (0:ℝ) L, f t = 0)
    (h₁ : ∀ t ≥ L, -(C*a^2*exp (C*a)) ≤ f t)
    (h₂ : ∀ t ≥ L, b/2 ≤ t → t ≤ 2*b →
        a*sinh (a*z)*(c*P n t (u 0)/t^2-C/t^4) ≤ f t)
    (hD : Target a b c z L u D) (w : Fin (n+2) → ℝ) :
    D - cost c C z * shape a b z * exp (colSq w/4) ≤ f (√(colSq (b • u+w))) := by
  let t := √(colSq (b • u+w))
  have ht : 0 ≤ t := sqrt_nonneg _
  have hp := (mul_pos (cost_pos hc hC hz) (shape_pos ha hb z)).le
  have hm := mul_nonneg hp (exp_pos (colSq w / 4)).le
  have hf : -(C*a^2*exp (C*a)) ≤ f t := by
    rcases lt_or_ge t L with h|h
    · rw [h₀ t ⟨ht,h⟩]
      exact neg_nonpos.mpr (by positivity)
    exact h₁ t h
  rcases le_total (b^2/4) (colSq w) with hw|hw
  · have h := outside hc hC hz ha hb hab hw hD.1
    exact (by linarith only [h] : D-cost c C z * shape a b z * exp (colSq w/4) ≤
      -(C*a^2*exp (C*a))).trans hf
  have hbt : t ∈ Icc (b/2) (2*b) := noise_band ha hab hu hw
  rcases lt_or_ge t L with hh|hh
  · have hd : D = 0 := hD.2.resolve_right (fun h => by linarith [h.1,hbt.1])
    rw [hd,h₀ _ ⟨ht,hh⟩]
    exact sub_nonpos.mpr hm
  have hs : 0 < sinh (a*z) := sinh_pos_iff.mpr (by positivity)
  have hd : D ≤ a*sinh (a*z)*(c*P n t (u 0)/t^2) := by
    rcases hD.2 with h|h
    · rw [h]
      have := (P_mem n (hL.trans hh) (first_mem hu)).1
      positivity
    exact h.2 t hbt
  have hn : 0 ≤ colSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcost := (inside hc hC hz ha hb (hL.trans hh) hbt.1).trans
    (le_mul_of_one_le_right hp (one_le_exp_iff.mpr (by positivity : 0 ≤ colSq w/4)))
  exact (sub_le_sub hd hcost).trans (by
    rw [← mul_sub]
    exact h₂ t hh hbt.1 hbt.2)


def total (n : ℕ) (c C z : ℝ) :=
  cost c C z * (|∫ w : Fin (n+2) → ℝ, exp (colSq w/4) ∂gaussian 0| + 1)

theorem total_pos (n : ℕ) (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) :
    0 < total n c C z := mul_pos (cost_pos hc hC hz) (by positivity)

theorem integrated (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) (hL : 2 ≤ L)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a ≤ 3*b) (hu : colSq u = 1)
    (hi : Integrable (fun T => f (√(colSq T))) (gaussian (b • u)))
    (h₀ : ∀ t ∈ Ico (0:ℝ) L, f t = 0)
    (h₁ : ∀ t ≥ L, -(C*a^2*exp (C*a)) ≤ f t)
    (h₂ : ∀ t ≥ L, b/2 ≤ t → t ≤ 2*b →
        a*sinh (a*z)*(c*P n t (u 0)/t^2-C/t^4) ≤ f t)
    (hD : Target a b c z L u D) :
    D - total n c C z * shape a b z ≤ ∫ T, f (√(colSq T)) ∂gaussian (b • u) := by
  have hm : Measurable (fun w => b • u+w) := measurable_const.add measurable_id
  rw [← shifted_gaussian (b • u)] at hi ⊢
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  have h₃ := (Fisher.noise_exp (n+2)).const_mul (cost c C z * shape a b z)
  have h := integral_mono ((integrable_const D).sub h₃) (hi.comp_measurable hm)
    (conditional_lower hc hC hz hL ha hb hab hu h₀ h₁ h₂ hD)
  simp only [Pi.sub_apply,Function.comp_apply] at h
  rw [integral_sub (integrable_const D) h₃,integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  refine le_trans (sub_le_sub le_rfl ?_) h
  rw [total,mul_right_comm _ (shape a b z)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (cost_pos hc hC hz).le)
      (shape_pos ha hb z).le

end CLRT.Favor.Outer
