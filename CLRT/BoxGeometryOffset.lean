module

public import CLRT.BoundaryBoxes
public import CLRT.BoxMassCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbing a CLRT boundary point

In the standardized cell coordinates, y = z / √q. The acceptance boundary
is d = (q + c(q)) (1 - y² / c(q)). We first bound its variation over the
q and y intervals of one cell, uniformly over all admissible centers.
-/

@[expose] public section
noncomputable section

open Set
namespace CLRT.Scale

variable {a y C r : ℝ}

/-- Variation of the squared projection across a box in `sec:boundary`. -/
theorem cell_sq_le (ha : 0 ≤ a) (hy : y ∈ Ioc a (a+r)) (hC : a+r ≤ C) :
    |y^2-a^2| ≤ 2*C*r := by
  have hf : 0 ≤ y-a := sub_nonneg.mpr hy.1.le
  have hg : 0 ≤ y+a := by linarith only [ha,hy.1]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg hg,abs_of_nonneg hf]
  apply mul_le_mul _ _ hf (by linarith only [hg,hy.1,hy.2,hC])
  · linarith only [hy.1,hy.2,hC]
  · linarith only [hy.2]

private theorem ratio_le {c c' m : ℝ}
    (ha : 0 ≤ a) (hy : y ∈ Ioc a (a+r)) (hC : a+r ≤ C)
    (hc : 0 < c) (hm : 0 < m) (hc' : m ≤ c')
    (hr : |c'-c| ≤ r) (hu : a^2/c ≤ 1) :
    |y^2/c'-a^2/c| ≤ ((2*C+1)/m)*r := by
  have hp := hm.trans_le hc'
  have h : 0 ≤ a^2/c := by positivity
  have he : c'*(y^2/c'-a^2/c) = y^2-a^2 - (c'-c)*(a^2/c) := by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',sub_mul,mul_div_cancel₀ _ hc.ne']
    ring
  rw [div_mul_eq_mul_div,le_div_iff₀' hm]
  calc
    _ ≤ c' * |y^2/c'-a^2/c| := mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
    _ ≤ |y^2-a^2| + |(c'-c)*(a^2/c)| := by
      rw [← show |c' * (y^2/c'-a^2/c)| = c' * |y^2/c'-a^2/c| by
        rw [abs_mul,abs_of_pos hp], he]
      exact abs_sub _ _
    _ ≤ 2*C*r + r*1 := by
      rw [abs_mul,abs_of_nonneg h]
      exact add_le_add (cell_sq_le ha hy hC) (mul_le_mul hr hu h ((abs_nonneg _).trans hr))
    _ = _ := by ring

variable {q Q d B c c' m : ℝ}

private theorem rim_move
    (hq : 1 ≤ q) (hQ : Q ∈ Ioc q (q+r)) (hu : Q ≤ 2*B)
    (ha : 0 ≤ a) (hy : y ∈ Ioc a (a+r)) (hC : a+r ≤ C)
    (hc : 0 < c) (hm : 0 < m) (hc' : m ≤ c') (hcB : c' ≤ B)
    (hr : |c'-c| ≤ r) (hB : 1 ≤ B)
    (hd : 0 ≤ d) (he : (q+c)*(1-a^2/c) = d) :
    |(Q+c')*(1-y^2/c') - d| ≤ (2 + 3*((2*C+1)/m))*B*r := by
  have h₁ : 0 ≤ 1-a^2/c := by
    apply nonneg_of_mul_nonneg_right (he.ge.trans' hd) (by linarith only [hq,hc])
  have h₂ : 1-a^2/c ≤ 1 := sub_le_self _ (by positivity)
  have h₃ : |Q+c'-(q+c)| ≤ 2*r := by
    rw [show Q+c'-(q+c) = (Q-q)+(c'-c) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (sub_pos.mpr hQ.1)]
    linarith only [hQ.2,hr]
  have hr' := (abs_nonneg _).trans hr
  have h₄ := ratio_le ha hy hC hc hm hc' hr (by linarith only [h₁])
  have hp : 0 ≤ Q+c' := by linarith only [hq,hQ.1,hm,hc']
  rw [show (Q+c')*(1-y^2/c') - d =
      (Q+c'-(q+c))*(1-a^2/c) - (Q+c')*(y^2/c'-a^2/c) by rw [← he]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg hp]
  calc
    _ ≤ 2*r*1 + 3*B*(((2*C+1)/m)*r) := by
      apply add_le_add (mul_le_mul h₃ h₂ h₁ (by positivity))
      exact mul_le_mul (by linarith only [hu,hcB]) h₄ (abs_nonneg _) (by linarith only [hB])
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hB hr']

/-- Appendix `sec:boundary`. The half-open cell changes the CLRT offset by
O(Br) in addition to the displacement of the residual coordinate, where
B is the squared scale A². The bound is uniform over all cell centers. -/
theorem cell_offset (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hm : 0 < m) (hm' : (chiCalibration n).F m = 1-α)
    (hB : 1 ≤ B) (hcB : knownCritical n α 0 ≤ B)
    (hq : 1 ≤ q) (hu : q+r ≤ 2*B)
    (ha : 0 ≤ a) (hC : a+r ≤ C) (hd : 0 ≤ d)
    (he : (q + knownCritical n α q)*(1-a^2/knownCritical n α q) = d)
    {d' : ℝ} {x : Data} (hx : x ∈ cell q a d' r) :
    |offset n α x - (x.2-d)| ≤ (2 + 3*((2*C+1)/m))*B*r := by
  obtain ⟨hQ,hy,_⟩ := hx
  have hq' := zero_le_one.trans hq
  have hp : 0 < x.1.1 := hq'.trans_lt hQ.1
  have hc : 0 < knownCritical n α x.1.1 := critical_positive n hα _
  have hbound : m < knownCritical n α x.1.1 ∧ knownCritical n α x.1.1 ≤ knownCritical n α 0 := by
    simp only [knownCritical,max_eq_left hp.le,max_self]
    exact Calibration.cutoff_bounds _ hα hp.le hm hm'
  have hr : |knownCritical n α x.1.1-knownCritical n α q| ≤ r := by
    have h := (Calibration.cutoff_lipschitz (chiCalibration n) hα).dist_le_mul
      x.1.1 hp.le q hq'
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_of_pos (sub_pos.mpr hQ.1)] at h
    simp only [knownCritical,max_eq_left hp.le,max_eq_left hq']
    exact h.trans (sub_le_iff_le_add'.mpr hQ.2)
  have H := rim_move hq hQ (hQ.2.trans hu) ha hy hC (critical_positive n hα q) hm
    hbound.1.le (hbound.2.trans hcB) hr hB hd he
  rw [show offset n α x - (x.2-d) =
      -((x.1.1 + knownCritical n α x.1.1) *
        (1 - (x.1.2 / Real.sqrt x.1.1)^2 / knownCritical n α x.1.1) - d) by
    rw [offset, xx, div_pow, Real.sq_sqrt hp.le]
    field_simp
    ring,abs_neg]
  exact H

end CLRT.Scale
