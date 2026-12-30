module

public import CLRT.FavorField
public import CLRT.DirectionUpperCap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical cap and tilt estimates for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open DirectionUpper

variable {B τ : ℝ} {u v : Fin (n+2) → ℝ}

theorem cap_scale (n : ℕ) (hτ : 0 < τ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let J := sphereF (0:Fin (n+2)) (B^2)
      (∫ v, tilt u (τ/2*B) v ∂directions (n+2)) ≤ C * (exp (-B) * J) ∧
      c * (exp (-B) * J) ≤ (directions (n+2)).real (cap u (1/B)) := by
  obtain ⟨c,hc,ha⟩ := scaled_tilt (n+1)
  obtain ⟨d,hd,hm⟩ := cap_lower (n+1) zero_lt_one
  let A := √(τ/2)
  have hA : 0 < A := by unfold A; positivity
  have hA' : A^2 = τ/2 := sq_sqrt (by positivity)
  have h₁ := ha.comp Real.tendsto_sqrt_atTop
  have h₂ := ha.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hA)
  refine ⟨d/(2*c),4/A^(n+1),by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_sqrt_atTop.eventually hm,
    h₁.eventually (eventually_le_nhds (show c < 2*c by linarith)),
    h₁.eventually (eventually_ge_nhds (half_lt_self hc)),
    h₂.eventually (eventually_le_nhds (show c < 2*c by linarith))]
    with B hB hcap hc₁ hc₂ hc₃ u hu
  have hcap' := hcap u hu
  dsimp only [Function.comp_apply] at hc₁ hc₂ hc₃
  rw [mul_pow,mul_pow A (√B) 2,hA',sq_sqrt hB.le] at hc₃
  rw [sq_sqrt hB.le] at hc₁ hc₂ hcap'
  intro J
  constructor
  · rw [tilt_eq 0 hu]
    apply le_of_mul_le_mul_left _ (show 0 < A^(n+1)*√B^(n+1) by positivity)
    refine hc₃.trans ?_
    convert mul_le_mul_of_nonneg_left hc₂ (show (0:ℝ) ≤ 4 by norm_num) using 1
    · ring
    · unfold J;field_simp
  · apply le_of_mul_le_mul_left _ (show 0 < √B^(n+1) by positivity)
    refine le_trans ?_ hcap'
    convert mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ d/(2*c) by positivity) using 1
    · unfold J;ring
    · field_simp

end CLRT.Favor
