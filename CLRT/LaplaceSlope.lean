module

public import CLRT.LaplaceOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The removable singularity in the fixed point equation of `lem:cal`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Laplace

theorem H_real_deriv (n j : ℕ) {c r : ℝ} (hc : 0 < c) (hr : r ∈ Ico (0:ℝ) 1) :
    (iteratedDeriv j (H n c) r).im = 0 := by
  have hs : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1]; exact hr.2
  have h := Singularity.coeff_real (x := r) ((H_regular n).right _
    (Complex.ofReal_mem_slitPlane.mpr hc) _ hs)
    (by
      filter_upwards [gt_mem_nhds hr.2] with y hy
      rw [H_real n hc hy,Complex.ofReal_im]) j
  rw [Singularity.coeff,← Complex.ofReal_natCast,Complex.div_ofReal_im,
    div_eq_zero_iff] at h
  exact h.resolve_right (by positivity)

def slopeG (c : ℝ) (w : ℂ) := dslope G c (c+w)

theorem slope_real {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (dslope G c y).im = 0 := by
  by_cases h : y = c
  · subst y
    rw [dslope_same]
    have h := Singularity.coeff_real (x := c) (G_analytic _
      (Complex.ofReal_mem_slitPlane.mpr hc))
      (by
        filter_upwards [lt_mem_nhds hc] with x hx
        rw [G_real hx,Complex.ofReal_im]) 1
    simpa [Singularity.coeff] using h
  · rw [dslope_of_ne _ (Complex.ofReal_injective.ne h),
      slope_def_field,G_real hc,G_real hy,← Complex.ofReal_sub,← Complex.ofReal_sub,
      ← Complex.ofReal_div,Complex.ofReal_im]


theorem slope_ne_zero {c : ℝ} (hc : 0 < c) : deriv G c ≠ 0 := by
  intro h
  have hd := G_deriv hc
  rw [h,Complex.zero_re] at hd
  exact lt_irrefl _ hd

theorem slope_disk {c : ℝ} (hc : 0 < c) :
    ∃ R b : ℝ, 0 < R ∧ 0 < b ∧
      (∀ w ∈ ball (0:ℂ) R, (c:ℂ)+w ∈ Complex.slitPlane ∧ b ≤ ‖slopeG c w‖) ∧
      AnalyticOnNhd ℂ (slopeG c) (ball 0 R) := by
  have hs := Complex.ofReal_mem_slitPlane.mpr hc
  have hd := ((Complex.differentiableOn_dslope (Complex.isOpen_slitPlane.mem_nhds hs)).mpr
    G_analytic.differentiableOn).analyticOnNhd Complex.isOpen_slitPlane
  let b := ‖deriv G c‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr (slope_ne_zero hc))
  have ht : Tendsto (fun w : ℂ => (c:ℂ)+w) (𝓝 0) (𝓝 c) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).const_add (c:ℂ)
  have hy : ∀ᶠ w : ℂ in 𝓝 0, (c:ℂ)+w ∈ Complex.slitPlane ∧ b ≤ ‖slopeG c w‖ := by
    refine (ht.eventually (Complex.isOpen_slitPlane.mem_nhds hs)).and ?_
    have he := (hd _ hs).continuousAt.norm.tendsto.comp ht
    rw [dslope_same] at he
    exact he.eventually (le_mem_nhds (by unfold b at *; linarith))
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hy
  refine ⟨R,b,hR,hb,fun w hw => h hw,?_⟩
  intro w hw
  exact (hd _ (h hw).1).comp (f := fun z : ℂ => (c:ℂ)+z) (analyticAt_const.add analyticAt_id)

end CLRT.Laplace
