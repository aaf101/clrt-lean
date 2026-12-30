module

public import CLRT.ABCMixedEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exponential margins for the right side of `eq:ABC`

On the curved boundary q − U ≤ d. Above the boundary intercept,
the two coefficients are v and 1 − v. The same strict margin
therefore works in both regions.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CLRT.Volterra
namespace CLRT.ABC

/-- r is an upper bound for the real part of the complex scale.
The strict inequalities leave room for the square root error. -/
structure Margin (D v r β : ℝ) : Prop where
  lower : 0 < β
  upper : β < 1
  scale : 0 < r
  lag : r-D < β
  angle : r*(1-v) < β
  axis : r*v < β

variable {D v r β q d U M : ℝ}

theorem margin_exists {L : ℝ} (hL : L ∈ Ioo (1:ℝ) 2)
    (hD : L-1 < D) (hv : 1-1/L < v) (hv' : v < 1/2) :
    ∃ r β : ℝ, L < r ∧ Margin D v r β := by
  have hp : 0 < L := zero_lt_one.trans hL.1
  have h₁ : L*(1-v) < 1 := by
    have he : 1-v < 1/L := by linarith
    linarith [(lt_div_iff₀ hp).mp he]
  have h₂ : L*v < 1 := by nlinarith [hL.2]
  have hc : ∀ᶠ x : ℝ in 𝓝[>] L,
      x-D < 1 ∧ x*(1-v) < 1 ∧ x*v < 1 := by
    have ht : Tendsto id (𝓝[>] L) (𝓝 L) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((ht.sub_const D).eventually
      (gt_mem_nhds (by linarith : L-D < 1))).and
      (((ht.mul_const (1-v)).eventually
        (gt_mem_nhds h₁)).and
       ((ht.mul_const v).eventually (gt_mem_nhds h₂)))
  obtain ⟨t,⟨ht,hv₁,hv₂⟩,hlt⟩ := (hc.and self_mem_nhdsWithin).exists
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt zero_lt_one (max_lt ht (max_lt hv₁ hv₂)))
  simp only [max_lt_iff] at hb
  exact ⟨t,b,hlt,hb.1,hb',hp.trans hlt,hb.2.1,hb.2.2.1,hb.2.2.2⟩


theorem Margin.axis_bound (h : Margin D v r β) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    r*((1-v)*q+v*d) ≤ β*(q+d) := by
  rw [mul_add,← mul_assoc,← mul_assoc r, mul_add β]
  exact add_le_add (mul_le_mul_of_nonneg_right h.angle.le hq)
    (mul_le_mul_of_nonneg_right h.axis.le hd)

theorem Margin.flat (h : Margin D v r β) {l : ℝ} (hl : l ≤ r)
    (hv : v ∈ Icc (0:ℝ) 1) (hU : U ∈ Icc (0:ℝ) q) (hd : q-U ≤ d) :
    l*q - min (D*q) (v*U*l) ≤ β*(q+d) := by
  have hq := hU.1.trans hU.2
  have hd' := (sub_nonneg.mpr hU.2).trans hd
  rcases le_total (D*q) (v*U*l) with ht|ht
  · rw [min_eq_left ht,← sub_mul]
    exact (mul_le_mul_of_nonneg_right ((sub_le_sub hl (le_refl D)).trans h.lag.le) hq).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd') h.lower.le)
  · rw [min_eq_right ht]
    have hp := sub_nonneg.mpr ((mul_le_of_le_one_left hU.1 hv.2).trans hU.2)
    have he : q-v*U ≤ (1-v)*q+v*d := by nlinarith only [mul_le_mul_of_nonneg_left hd hv.1]
    rw [mul_comm (v*U),← mul_sub]
    exact (mul_le_mul hl he hp h.scale.le).trans (h.axis_bound hq hd')


theorem Margin.absorb (h : Margin D v r β) (M : ℝ) (hq : 0 ≤ q) :
    M*Real.sqrt q ≤ (1-β)*q/4 + M^2/(1-β) := by
  have hp := sub_pos.mpr h.upper
  rw [add_comm _ (M^2/(1-β)),← sub_le_iff_le_add,le_div_iff₀ hp]
  have he := congrArg (fun t => (1-β)^2*t) (Real.sq_sqrt hq)
  nlinarith only [he,sq_nonneg ((1-β)*Real.sqrt q-2*M)]

theorem Margin.boundary {l : ℝ} (h : Margin D v r β) (hl : l ≤ r)
    (hv : v ∈ Icc (0:ℝ) 1) (hU : U ∈ Icc (0:ℝ) q) (hd : q-U ≤ d) (M : ℝ) :
    l*q/2 + (-min (D*q) (v*U*l)/2 + M*Real.sqrt q) ≤
      M^2/(1-β) + ((1+β)/2)*(q+d)/2 := by
  have hd' := (sub_nonneg.mpr hU.2).trans hd
  linarith only [h.flat hl hv hU hd,h.absorb M (hU.1.trans hU.2),
    mul_nonneg (sub_nonneg.mpr h.upper.le) hd']

end CLRT.ABC
