module

public import CLRT.FavorCapIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform shell bounds for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open DirectionUpper

variable {B τ : ℝ} {u v : Fin (n+2) → ℝ}

/-- In the central shells the exponential moments cost a factor
uniform in b,t and u, both with and without the field envelope.
The cap of chord radius √(2/B) recovers this same scale. -/
theorem cap_bounds (n : ℕ) (hτ : 0 < τ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ b : ℝ, b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let B := b*t
      let J := sphereF (0:Fin (n+2)) (B^2)
      let f := fun v => Real.exp (-τ*B*(1-colDot v u))
      let g := fun v => f v * P n t (v 0)
      let h := fun v => if B*(1-colDot v u) ≤ 1 then P n t (v 0) else 0
      Integrable f (directions (n+2)) ∧ Integrable g (directions (n+2)) ∧
      Integrable h (directions (n+2)) ∧
      Real.exp B * (∫ v, f v ∂directions (n+2)) ≤ C*J ∧
      Real.exp B * (∫ v, g v ∂directions (n+2)) ≤ C*J*P n t (u 0) ∧
      c*J*P n t (u 0) ≤ Real.exp B * (∫ v, h v ∂directions (n+2)) := by
  obtain ⟨c,C,hc,hC,ha⟩ := cap_scale n hτ
  obtain ⟨L,hL⟩ := eventually_atTop.mp ha
  let W := 8*(2+48/τ)^3
  have hW : 0 < W := by unfold W;positivity
  refine ⟨c/5832,max C (W*C),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop L] with t ht htL
  intro b _ hb u hu B J f g h
  have ht' : 0 < t := by linarith
  have hb' : 1 ≤ b := by linarith
  have hB : t^2 ≤ 2*B := by unfold B;nlinarith
  have hB' : 0 < B := by nlinarith
  have hp := (P_mem n ht (first_mem hu)).1
  have hJ : 0 < J := sphereF_pos _ (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := hL B (htL.trans (le_mul_of_one_le_left ht'.le hb')) u hu
  have hi := tilt_int 0 hu (show 0 ≤ τ*B by positivity)
  obtain ⟨hj,hk⟩ := tilt_weighted n hτ ht hB hu
  obtain ⟨hl,hm⟩ := cap_weighted n ht hB hu
  have he : f = tilt u (τ*B) := by
    ext v
    simp only [f,tilt,gap,neg_mul]
  have hg : g = fun v => tilt u (τ*B) v * P n t (v 0) := by unfold g;rw [he]
  rw [hg,he]
  refine ⟨hi,hj,hl,?_,?_,?_⟩
  · have hs : (∫ v, tilt u (τ*B) v ∂directions (n+2)) ≤
        ∫ v, tilt u (τ/2*B) v ∂directions (n+2) := by
      refine integral_mono_ae hi (tilt_int 0 hu (by positivity)) ?_
      filter_upwards [directions_unit (0:Fin (n+2))] with v hv
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) (gap_nonneg hu hv))
    refine (mul_le_mul_of_nonneg_left (hs.trans h₁) (exp_pos B).le).trans ?_
    rw [exp_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le)
    exact le_of_eq (by unfold J;field_simp)
  · refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left h₁
      (by positivity))) (exp_pos B).le).trans ?_
    rw [exp_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ.le) hp.le)
    exact le_of_eq (by unfold W J;field_simp)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans
      (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ P n t (u 0)/5832 by positivity))
        hm) (exp_pos B).le)
    rw [exp_neg]
    exact le_of_eq (by unfold J;field_simp)

end CLRT.Favor
