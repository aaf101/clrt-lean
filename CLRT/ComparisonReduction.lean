module

public import CLRT.NegativeGap
public import CLRT.ComparisonAnalytic
public import CLRT.MainReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory

namespace CLRT.Scale

variable {n : ℕ} {α ξ τ η : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- Appendix C.2, `eq:tiny`, for the entire small complex disk.
The smallness bound holds for every admissible branch on the specified
window, with constants independent of the individual prior. -/
theorem Vanishing.disk (hv : Vanishing n hα ξ τ μ A) (hτ : 0 < τ)
    {b d K : ℝ} (hb : 0 < b) (hd : 0 < d) (hK : 1 ≤ K) (hη : 0 < η)
    (hx : ∀ᶠ j in atTop, ∀ w ∈ Icc (-d) 0, Boxes n hα ξ τ η (A j) (μ j) w) :
    ∃ r ∈ Ioc (0:ℝ) b, ∀ᶠ j in atTop, ∀ F, Window n α (A j) b K F →
      ∀ w : ℂ, ‖w‖ ≤ r →
        ‖continued n (A j) (μ j) F w‖ ≤ Real.exp (-(2*η/9)*(A j)^2) := by
  obtain ⟨u,hu,hg⟩ := comparison_growth (0 : Fin (n+2)) hη hτ hK
  let r := min (min b d) (min u 1) / 200
  have hr : 0 < r := by unfold r; positivity
  have hs : 200*r ≤ b ∧ 200*r ≤ d ∧ 200*r ≤ u ∧ 200*r ≤ 1 := by
    have h : 200*r = min (min b d) (min u 1) := by unfold r; ring
    rw [h]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hrb,hrd,hru,hr1⟩ := hs
  refine ⟨r,⟨hr,by linarith⟩,?_⟩
  filter_upwards [hv.negative hη,hx,hv.growth.eventually hg] with j hj hxj hg'
  intro F hF w hw
  have hsub : closedBall (0:ℂ) (200*r) ⊆ closedBall 0 b := closedBall_subset_closedBall hrb
  have hdiff := (comparison_analytic (0 : Fin (n+2)) (A j) (μ j) hF.analytic hF.ne).mono hsub
  apply comparison_interp hr hη (a := A j) (continued n (A j) (μ j) F) hdiff _ _ w hw
  · rintro t ⟨hlo,hhi⟩
    rw [← Complex.ofReal_neg]
    apply hj b K F hF (-t) (by linarith)
    · rw [abs_neg,abs_of_pos (hr.trans_le hlo)]
      linarith
    exact hxj _ ⟨by linarith,by linarith⟩
  · intro z hz
    have hzb := hF.bound _ (hsub hz)
    have hz' := mem_closedBall_zero_iff.mp hz
    exact hg' _ (hv.scale j) _ _ _ (by linarith) hzb (root_bound hK (hz'.trans hr1) hzb)


/-- `sec:boundary` through `eq:tiny`. Only the analytic calibration window
and the two real transfer estimates are required to apply the comparison. -/
theorem comparison_of_boxes (hτ : 0 < τ)
    (hw : CalibrationWindow n α) (hb : BoxEstimates n hα ξ τ) :
    ComparisonStep n hα ξ τ := by
  intro μ A hv
  obtain ⟨b,K,hb',hK,hF⟩ := hw
  obtain ⟨η,d,hη,hd,hx⟩ := hb μ A hv
  obtain ⟨r,hr,hs⟩ := hv.disk hτ hb' hd hK hη hx
  refine ⟨id,strictMono_id,r,2*η/9,hr.1,by positivity,?_⟩
  filter_upwards [hs,hv.growth.eventually hF] with j hj hf
  obtain ⟨F,hf⟩ := hf
  rintro w ⟨hl,hu⟩
  intro c z hz
  have hwr : |w| ≤ r := by rwa [abs_of_nonneg hl]
  have he := hj F hf w (by rwa [Complex.norm_real,Real.norm_eq_abs])
  have he' : (z:ℂ)^2 = (w:ℂ)*axisCut n α (A j^2*(1-w)) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hz
  rwa [hf.agrees _ (hwr.trans hr.2) he'] at he

end CLRT.Scale

namespace CLRT
open Scale

/-- `lem:positive`. This formulation separates the two real transfers
of Appendix C from the complex extension of the calibration law. -/
theorem lemma_one_of_analytic_inputs
    (hs : ∀ n, Sector.Estimate n)
    (hw : ∀ n α, α ∈ Ioo (0:ℝ) 1 → CalibrationWindow n α)
    (hb : ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0:ℝ) 1) ⦃ξ c τ : ℝ⦄,
      0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1-α →
      0 < τ → τ < min (1/2) (c/2) → BoxEstimates n hα ξ τ)
    (hd : ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0:ℝ) 1) ⦃ξ c τ : ℝ⦄,
      0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1-α →
      0 < τ → τ < min (1/2) (c/2) →
      ∃ M : ℝ, 3 < M ∧ SpectralStep (Real.sqrt (c/τ)) M ∧ PoleStep n hα ξ c τ M) :
    LemmaOne := by
  apply lemma_one_of_estimates
  refine ⟨hs,?_⟩
  intro n α hα ξ c τ hξ hc he hτ hu
  exact ⟨comparison_of_boxes hτ (hw n α hα) (hb n hα hξ hc he hτ hu),
    hd n hα hξ hc he hτ hu⟩

end CLRT
