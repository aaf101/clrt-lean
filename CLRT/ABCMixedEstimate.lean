module

public import CLRT.ABCMixedBound
public import CLRT.ABCPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two envelopes for the mixed kernel in `eq:ABC`

The first envelope covers bounded data and the integrable region
to the left of one. The sharper second bound applies above the
intercept where the parallel coordinate is set equal to zero.
-/

@[expose] public section
noncomputable section
open Set CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

/-- Common bounds on the shifts, power weights and angular amplitude. -/
structure Control (s L ω : ℂ) (w : ℕ → ℝ → ℂ) (v D p a S K : ℝ) : Prop where
  angle : v ∈ Ioc (0:ℝ) 1
  length : D ∈ Ioc (0:ℝ) 1
  pos : 0 < p
  lower : -1+p ≤ s.re
  upper : s.re ≤ -p
  weight : 0 < a
  power : a ≤ ω.re
  region : D ≤ L.re
  scale : ‖L‖ ≤ S
  coef : 0 < K
  amplitude : AngularControl s w D v K

variable {s L ω : ℂ} {w : ℕ → ℝ → ℂ} {v D p a S K q y d r : ℝ}

private theorem Control.lag (h : Control s L ω w v D p a S K)
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 D) :
    0 ≤ (L-ξ).re ∧ (L-ξ).re ≤ L.re ∧ ‖L-ξ‖ ≤ S+1 := by
  rw [Complex.sub_re,Complex.ofReal_re]
  exact ⟨sub_nonneg.mpr (hξ.2.trans h.region),sub_le_self _ hξ.1,
    (norm_sub_le _ _).trans (add_le_add h.scale
      ((Complex.norm_of_nonneg hξ.1).le.trans (hξ.2.trans h.length.2)))⟩

theorem Control.general (h : Control s L ω w v D p a S K)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d) (hr : L.re ≤ r) :
    ‖mixedJ s L ω w v D q y d‖ ≤ K*(((S+1+q*(S+1)^2)*y + (S+1)*(q+d))/2+1+v⁻¹)*
      Real.exp (r*(q+y+d)/2)/p/a := by
  have hS := (norm_nonneg _).trans h.scale
  refine mixedJ_bound h.pos h.lower h.upper h.angle h.length h.weight h.power h.coef.le
    h.amplitude (by positivity) (Real.exp_pos _).le ?_ ?_
  · intro ξ hξ
    obtain ⟨hl,hl',_⟩ := h.lag hξ
    exact (norm_J_le hl hq hy hd (left_mem_Icc.mpr zero_le_one)).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hl'.trans hr)
        (by positivity)) (by norm_num)))
  · intro ξ hξ x hx
    obtain ⟨hl,hl',hs⟩ := h.lag hξ
    have hu := norm_J_sub_zero_le hl hs hq hy hd
      (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans h.angle.2⟩)
    rw [div_mul_eq_mul_div, mul_div_assoc] at hu
    have hx' := hx.1
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hl'.trans hr)
        (by positivity)) (by norm_num))) (by positivity))


theorem Control.axis (h : Control s L ω w v D p a S K)
    (hq : 0 ≤ q) (hd : q ≤ d) (hr : L.re ≤ r) :
    ‖mixedJ s L ω w v D q 0 d‖ ≤ K*((S+1)*(q+d)/2+1+v⁻¹)*
      Real.exp (r*((1-v)*q+v*d)/2)/p/a := by
  have hS := (norm_nonneg _).trans h.scale
  have hd' := hq.trans hd
  have hv := h.angle.1
  have h₁ := h.length.1.le.trans (h.region.trans hr)
  have hm (ξ x : ℝ) (hξ : ξ ∈ Icc 0 D) (hx : x ∈ Icc 0 v) :
      (L-ξ).re*((1-x)*q+x*d)/2 ≤ r*((1-v)*q+v*d)/2 := by
    have hu := mul_nonneg (sub_nonneg.mpr h.angle.2) hq
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hb := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hd)
    exact mul_le_mul ((h.lag hξ).2.1.trans hr) (by linarith only [hb])
      (add_nonneg (mul_nonneg (sub_nonneg.mpr (hx.2.trans h.angle.2)) hq)
        (mul_nonneg hx.1 hd')) h₁
  have hh (ξ) (hξ : ξ ∈ Icc 0 D) := hm ξ 0 hξ (left_mem_Icc.mpr hv.le)
  simp only [sub_zero,one_mul,zero_mul,add_zero] at hh
  refine mixedJ_bound h.pos h.lower h.upper h.angle h.length h.weight h.power h.coef.le
    h.amplitude (by positivity) (Real.exp_pos _).le ?_ ?_
  · intro ξ hξ
    rw [J_zero,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,sub_zero,← mul_div_assoc]
    exact Real.exp_le_exp.mpr (hh ξ hξ)
  · intro ξ hξ x hx
    obtain ⟨hl,_,hs⟩ := h.lag hξ
    have hu := norm_J_sub_zero_axis hl hs hq hd' hx.1
    rw [div_mul_eq_mul_div,mul_div_assoc] at hu
    have hx' := hx.1
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (max_le (hh ξ hξ) (hm ξ x hξ hx))) (by positivity))

end CLRT.ABC
