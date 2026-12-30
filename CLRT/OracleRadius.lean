module

public import CLRT.OracleCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expansion of the conditional acceptance radius

In Appendix `sec:dirproof`, the critical value and the residual both
contribute at order 1/q. First combine them in the squared threshold,
then pass to its square root at the positive limiting critical value.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Oracle

/-- Appendix `sec:dirproof`. Radius of the acceptance interval in the
projected direction. Real square root is zero below zero. -/
def radius (n : ℕ) (α q d : ℝ) :=
  Real.sqrt (knownCritical n α q * (1 - d/(q + knownCritical n α q)))

private theorem residual_bound {q c d : ℝ} (hq : 0 < q) (hc : 0 < c) (hd : 0 ≤ d) :
    q * |Real.sqrt (c * (1 - d/(q+c))) - Real.sqrt c| ≤ Real.sqrt c * d := by
  have h : 1 - d/(q+c) ≤ 1 := sub_le_self _ (by positivity)
  have h₁ := Real.sqrt_le_one.mpr h
  have h₂ := Real.le_sqrt_self_iff.mpr h
  have he : |Real.sqrt (1 - d/(q+c)) - 1| ≤ d/(q+c) := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith only [h₂]
  have hm : q * (d/(q+c)) ≤ d :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le) (by positivity)).trans_eq
      (mul_div_cancel₀ d (add_pos hq hc).ne')
  rw [Real.sqrt_mul hc.le,← mul_sub_one,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hq.le).trans hm)
    (Real.sqrt_nonneg _)

/-- Appendix `sec:dirproof`. Uniform domination for the scaled change
of radius, including when the residual exceeds the second axis. -/
theorem radius_rate (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d : ℝ, 0 < q → 0 ≤ d →
      q * |radius n α q d - zStar hα| ≤ K*(1+d) := by
  obtain ⟨B,hB,h⟩ := cut_rate n hα
  let K := max B (Real.sqrt (knownCritical n α 0))
  refine ⟨K,lt_max_of_lt_left hB,?_⟩
  intro q d hq hd
  have hc : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le _ (Real.sqrt (knownCritical n α q)) _)
    hq.le)
  rw [mul_add,show K*(1+d) = K*d + K by ring]
  exact add_le_add ((residual_bound hq hc hd).trans
    (mul_le_mul_of_nonneg_right ((cut_upper n hα q).trans (le_max_right _ _)) hd))
    ((h q hq).trans (le_max_left _ _))

private theorem scaled_axis (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun X => X * (axisCut n α X - zStar hα ^ 2)) atTop
      (𝓝 (((n:ℝ)+1) * zStar hα ^ 2)) := by
  obtain ⟨B,_,h⟩ := Scale.pole_axis n hα (sq_pos_of_pos (zStar_spec hα).1)
    (FirstOrder.zStar_cdf hα)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := B)).div_atTop tendsto_id)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X he hX
  have hm := mul_le_mul_of_nonneg_left he.2 hX.le
  rw [← abs_of_pos hX,← abs_mul,abs_of_pos hX,mul_sub,mul_div_cancel₀ _ hX.ne'] at hm
  rw [Real.norm_eq_abs]
  apply hm.trans_eq
  change X * (B / X ^ 2) = B / X
  field_simp

private theorem axis_top (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} {q : ι → ℝ} (hq : Tendsto q l atTop) :
    Tendsto (fun i => q i + knownCritical n α (q i)) l atTop :=
  tendsto_atTop_mono (fun i => le_add_of_nonneg_right
    (FirstOrder.cutoff_positive (n+1) hα (q i)).le) hq

private theorem square_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} {q d : ι → ℝ} {d₀ : ℝ}
    (hq : Tendsto q l atTop) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i => q i * (knownCritical n α (q i) *
      (1 - d i/(q i + knownCritical n α (q i))) - zStar hα ^ 2)) l
      (𝓝 ((zStar hα)^2 * (((n:ℝ)+1)-d₀))) := by
  let c := fun i => knownCritical n α (q i)
  let X := fun i => q i + c i
  have hX : Tendsto X l atTop := axis_top n hα hq
  have hc : Tendsto c l (𝓝 (zStar hα ^ 2)) := (FirstOrder.cutoff_limit (n+1) hα).comp hq
  have h₁ := (hc.div_atTop hX).const_sub 1
  have h₂ := ((scaled_axis n hα).comp hX).sub (hc.mul hd)
  have he := h₁.mul h₂
  rw [sub_zero,one_mul,show ((n:ℝ)+1)*zStar hα ^ 2 - zStar hα ^ 2 * d₀ =
    zStar hα ^ 2 * (((n:ℝ)+1)-d₀) by ring] at he
  refine he.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < q i + c i := add_pos hi (FirstOrder.cutoff_positive (n+1) hα _)
  change (1 - c i / X i) * (X i * (axisCut n α (X i) - zStar hα ^ 2) - c i * d i) =
    q i * (c i * (1 - d i / X i) - zStar hα ^ 2)
  have hx : axisCut n α (X i) = c i := axisCut_on_curve n hα hi.le
  rw [hx]
  unfold X
  field_simp
  ring

/-- Appendix `sec:dirproof`. The leading change in the acceptance
radius has one contribution from the calibration expansion in
`eq:calibration-large` and another from the squared residual. -/
theorem radius_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} {q d : ι → ℝ} {d₀ : ℝ}
    (hq : Tendsto q l atTop) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i => q i * (radius n α (q i) (d i) - zStar hα)) l
      (𝓝 (zStar hα * (((n:ℝ)+1)-d₀)/2)) := by
  let Y := fun i => knownCritical n α (q i) * (1 - d i/(q i + knownCritical n α (q i)))
  have hz := (zStar_spec hα).1
  have hc : Tendsto (fun i => knownCritical n α (q i)) l (𝓝 (zStar hα ^ 2)) :=
    (FirstOrder.cutoff_limit (n+1) hα).comp hq
  have hy : Tendsto Y l (𝓝 (zStar hα ^ 2)) := by
    simpa only [sub_zero,mul_one] using
      hc.mul ((hd.div_atTop (axis_top n hα hq)).const_sub 1)
  have hr := hy.sqrt.add_const (zStar hα)
  rw [Real.sqrt_sq hz.le] at hr
  have h := (square_limit n hα hq hd).div hr (add_pos hz hz).ne'
  rw [show zStar hα ^ 2 * (((n:ℝ)+1)-d₀) / (zStar hα + zStar hα) =
    zStar hα * (((n:ℝ)+1)-d₀)/2 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [hy.eventually (lt_mem_nhds (sq_pos_of_pos hz))] with i hi
  change q i * (Y i - zStar hα ^ 2) / (Real.sqrt (Y i) + zStar hα) =
    q i * (Real.sqrt (Y i) - zStar hα)
  rw [div_eq_iff (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hz).ne',mul_assoc,
    mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt hi.le]

end CLRT.Oracle
