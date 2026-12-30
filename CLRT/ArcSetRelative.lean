module

public import CLRT.ArcSetLog

/-! Rates relative to the CLRT's expected arc length. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

variable {w : Fin (n+2) → ℝ}

private theorem log_r :
    Tendsto (fun R : ℝ => Real.log R / R^2) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact div_nonneg (Real.log_nonneg hR) (sq_nonneg R)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    calc
      _ ≤ R/R^2 := div_le_div_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos hR]) (sq_nonneg R)
      _ = _ := by field_simp

private theorem denominator_log {L : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hl : Tendsto (fun R => R * L R) atTop (𝓝 a)) :
    Tendsto (fun R => Real.log (L R) / R^2) atTop (𝓝 0) := by
  have ht := ((hl.log ha.ne').div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).sub log_r
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hl.eventually (lt_mem_nhds ha)] with R hR h
  have hL : 0 < L R := pos_of_mul_pos_right h hR.le
  rw [Real.log_mul hR.ne' hL.ne']
  ring

theorem LogRate.relative {g L : ℝ → ℝ} {c a : ℝ} (h : LogRate g c) (hc : 0 < c)
    (ha : 0 < a) (hl : Tendsto (fun R => R * L R) atTop (𝓝 a)) :
    LogRate (fun R => g R/L R) c := by
  unfold LogRate at *
  have ht := h.sub (denominator_log ha hl)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hl.eventually (lt_mem_nhds ha),
    h.eventually (gt_mem_nhds (neg_lt_zero.mpr hc))] with R hR hL hg
  have hL' : 0 < L R := pos_of_mul_pos_right hL hR.le
  have he : g R ≠ 0 := by
    intro he
    simp [he] at hg
  rw [Real.log_div he hL'.ne', sub_div]

/-- `cor:setsrate`. Relative to CLRT arc length, the optimal reduction
retains its exponential rate. -/
theorem relative_conventional (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : Fin (n+2) → ℝ} (hw : colSq w = 1)
    (hv : v.1^2+v.2^2 = 1) :
    LogRate (fun R => best C n hα reduction R w v / expected (clrtLevel n hα).1 R w v) (1/4) := by
  obtain ⟨_,_,h⟩ := conventional C n hα ht
  exact (h w hw v hv).1.2.relative (by norm_num) (mul_pos zero_lt_two (zStar_spec hα).1)
    (clrt_limit n hα hw hv)

end CLRT.Arc

