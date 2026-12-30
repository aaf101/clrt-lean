module

public import CLRT.SectorArc
public import CLRT.SectorCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Real
namespace CLRT.Sector

/-- Appendix B.1, `lem:exact`. On upper semicircles the wave phase
cancels on the left half-plane. Where the correction angle need not
be small, the radial center is small. -/
theorem rotated (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hs : Estimate n) :
    RotatedEstimate n α := by
  intro Y hY he
  refine ⟨1,zero_lt_one,?_⟩
  intro δ hδ L hL
  have hLp := zero_lt_one.trans_le hL
  have hb : 0 < budget n Y := by unfold budget; positivity
  let ε := δ / 4 / budget n Y
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨η,hη,hd⟩ := radial_uniform n Y (half_pos hδ)
  have hj := grid_atTop n
  obtain ⟨j,hR,hstop,hn,hp,hs'⟩ :=
    ((hj.eventually (eventually_ge_atTop L)).and
     ((hj.eventually (far n hα hY he (one_div_pos.mpr hLp))).and
      ((hj.eventually (near n hα hY he hη)).and
       ((hj.eventually (shift_error n hε)).and
        (hj.eventually (hs (Y * Real.exp 1) (by positivity) ε hε)))))).exists
  have hr := hLp.trans_le hR
  suffices hh : ∀ u ∈ Icc (-(π/2)) (π/2), ∀ h ∈ closedBall (0:ℂ) 1,
      ‖residual n α (point (radius n j) u)
        (rotate n (radius n j) u * arcCenter n α (amp n (radius n j) u)) h -
        arcModel n α (arcCenter n α (amp n (radius n j) u)) h‖ ≤ δ by
    obtain ⟨A,hA⟩ := make_arc n hα hY he hr hh hstop
    exact ⟨_,A,hR,hA⟩
  intro u hu h hm
  have hx := (amp_pos n hr u).le
  obtain ⟨hy,he'⟩ := arcCenter_spec n hα hY he hx
  have hq := hs' u hu
  rw [← wave_eq n j u] at hq
  refine (pointwise n hy (rotate_norm n _ _) (wave_norm n hr u) he'
    (arcCenter_uniform_bound n hα hY he hx) hε (hp u hu) hq hm
    (hd _ hy _ (rotate_norm n _ _) (hn u hu) h hm)).trans ?_
  rw [show ε * budget n Y = δ / 4 from div_mul_cancel₀ _ hb.ne']
  linarith


/-- Appendix B.1, `lem:exact`, for the probability limits used in
Appendix B.2. The sole extra hypothesis is the sector estimate. -/
theorem exact_of_estimate (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hs : Estimate n) : ExactForProbabilities n α :=
  exact_of_calibrationPath n hα (calibrationPath_of_rotated n hα (rotated n hα hs))

/-- The bounded-normalizer case of `lem:positive` now reduces to the
single quantitative estimate `eq:continuation-sectors`. -/
theorem dual_iff_growing (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hs : Estimate n) :
    DualBound n hα ξ τ ↔
      ∀ μ, Scale.GrowingScale (0 : Fin (n+2)) τ μ →
        ¬ Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0) :=
  dual_iff_growing_of_path n hα hξ hτ (calibrationPath_of_rotated n hα (rotated n hα hs))

end CLRT.Sector
