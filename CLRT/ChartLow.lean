module

public import CLRT.ChartWindow
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real chart mass and Fourier recovery for `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

variable {α B a : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
variable {X : Coordinates} {ψ : Test (Columns (n+2))}

/-- Real Gaussian-window bound of `sec:fisher` for a chart of dimension n+1. -/
def WindowControl (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (m : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X n hα ψ →
    ∀ a : ℝ, a^2 ≤ B^2 → ∀ H : Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2),
      (∫ x, ‖window (Chart.gain H ψ (clrtLevel n hα).1 a B) x‖) ≤ K*m B

private theorem unweighted :
    ∃ K : ℝ, 0 < K ∧ ∀ X ψ, feasible X n hα ψ → ∀ a B : ℝ, a^2 ≤ B^2 → 0 < B →
    Integrable (pairGain ψ (clrtLevel n hα).1 a B) (directions (n+2)) ∧
    B^4 * (∫ u, pairGain ψ (clrtLevel n hα).1 a B u ∂directions (n+2)) ≤ K := by
  obtain ⟨K,hK,h⟩ := weighted_pair n hα
  refine ⟨K,hK,?_⟩
  intro X ψ hψ a B ha hB
  have hh := h X ψ hψ a B ha hB (fun _ => 1) (fun _ => 0) measurable_const measurable_const
    ⟨1,fun _ _ => by simp⟩ (fun _ _ _ _ => by simp)
  simpa [probReal_univ] using hh

/-- `sec:fisher`, ν=1. The Gaussian average of the chart gain is O(B⁻³). -/
theorem one_window (hα : α ∈ Ioo (0:ℝ) 1) : WindowControl 0 hα (fun B => 1/B^3) := by
  obtain ⟨A,hA,ha⟩ := chart_integral 1 Nat.one_pos
  obtain ⟨D,hD,hd⟩ := unweighted (n:=0) (hα:=hα)
  have ht := tailMass_nonneg 1
  refine ⟨A*D+tailMass 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB X ψ hψ a hab H
  have hb := zero_lt_one.trans_le hB
  obtain ⟨hi,he⟩ := hd _ _ hψ a B hab hb
  let φ := (clrtLevel 0 hα).1
  have hp := ha _ hb H _ (paired_cont ψ φ a B) hi (fun u hu => (paired_nonneg hψ a B u hu).1)
  have hi' := ((paired_cont ψ φ a B).comp (mapped_cont H B)).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_closedBall 0 (B/2))
  refine (window_integral hψ H a hb).trans (add_le_add_left
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      hi' (ae_of_all _ ?_)).trans hp) _ |>.trans ?_)
  · intro x
    dsimp only [Function.comp_apply]
    rw [window_eq hψ]
    exact mul_le_of_le_one_right (paired_nonneg hψ a B _ (mapped_unit H B x)).1
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  · rw [pow_one]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hA.le hb.le),
      mul_le_mul_of_nonneg_right hB ht]


private def sample (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns 3)) (v : Fin 3 → ℝ)
    (a B : ℝ) (u : Fin 3 → ℝ) :=
  (weight v B u)^2 * pairGain ψ (clrtLevel 1 hα).1 a B u

private theorem sample_cont (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns 3)) (v : Fin 3 → ℝ)
    (a : ℝ) (hB : 0 < B) : Continuous (sample hα ψ v a B) := by
  have hw : Continuous (DirectionUpper.weight v B) := by
    have hr : Continuous (rad v B) := by unfold rad colSq; fun_prop
    exact (continuous_const.div hr (fun u => (rad_pos _ hB _).ne')).log
      (fun u => (div_pos (by norm_num) (rad_pos v hB u)).ne')
  exact (hw.pow 2).mul (paired_cont ψ _ a B)

private theorem weighted (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ψ, feasible X 1 hα ψ → ∀ a B : ℝ, a^2 ≤ B^2 →
      1 ≤ B → 1 ≤ Real.log B → ∀ v : Fin 3 → ℝ, colSq v = 1 →
      Integrable (sample hα ψ v a B) (directions 3) ∧
      B^4 * (∫ u, sample hα ψ v a B u ∂directions 3) ≤ K * Real.log B := by
  obtain ⟨K,hK,h⟩ := weighted_pair 1 hα
  obtain ⟨A,hA,hg⟩ := energy
  refine ⟨K*A,by positivity,?_⟩
  intro X ψ hψ a B ha hB hl v hv
  have hb := zero_lt_one.trans_le hB
  have hb' (u) (hu : colSq u = 1) : weight v B u ∈ Icc 0 (4*B) ∧
      slope v B u ∈ Icc 0 (4*B) := by
    have ht := weight_range hv hB hu
    have hs := slope_range v hb u
    exact ⟨⟨ht.1,by linarith [ht.2,hs.2]⟩,hs.1,by linarith [hs.2]⟩
  obtain ⟨hi,he⟩ := h X ψ hψ a B ha hb (weight v B) (slope v B) (weight_meas _ _)
    (slope_meas _ _) ⟨4*B,hb'⟩ (fun u w _ _ => weight_change _ hb _ _)
  exact ⟨hi,he.trans ((mul_le_mul_of_nonneg_left (hg B hB hl v hv) hK.le).trans_eq
    (mul_assoc _ _ _).symm)⟩


private theorem two_estimate {x y t K D : ℝ} (hB : 1 ≤ B) (hl : 1 ≤ Real.log B)
    (ht : 0 ≤ t) (hK : 0 < K)
    (h : (Real.log B)^2*x ≤ 514 * (K*B^2*y)) (he : B^4*y ≤ D * Real.log B) :
    x + t/B^4 ≤ (514*K*D+t)*(1/(B^2*Real.log B)) := by
  have hb := zero_lt_one.trans_le hB
  have hL := zero_lt_one.trans_le hl
  have hz : Real.log B ≤ B^2 := by nlinarith [Real.log_le_self hb.le]
  rw [add_mul]
  apply add_le_add
  · field_simp
    apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [mul_le_mul_of_nonneg_left he hK.le,mul_le_mul_of_nonneg_left h (sq_nonneg B)]
  · field_simp
    exact mul_le_mul_of_nonneg_left hz ht

/-- `sec:fisher`, ν=2. The Gaussian-window mass is O(1/(B² log B)).
On the central chart compare the Gaussian weight directly to the logarithmic
Fisher weight, integrating the complement with the Gaussian tail estimate. -/
theorem two_window (hα : α ∈ Ioo (0:ℝ) 1) :
    WindowControl 1 hα (fun B => 1/(B^2*Real.log B)) := by
  obtain ⟨K,hK,hc⟩ := chart_integral 2 (by decide)
  obtain ⟨D,hD,hd⟩ := weighted hα
  have ht := tailMass_nonneg 2
  refine ⟨514*K*D+tailMass 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with B hB hl X ψ hψ a hab H
  have hb := zero_lt_one.trans_le hB
  let v := mapped H B 0
  have hv : colSq v = 1 := mapped_unit _ _ _
  obtain ⟨hi,he⟩ := hd _ _ hψ a B hab hB hl v hv
  have hg := sample_cont hα ψ v a hb
  have hp := hc _ hb H _ hg hi (fun u hu =>
    mul_nonneg (sq_nonneg _) (paired_nonneg hψ a B u hu).1)
  have hi' := ((hg.comp (mapped_cont H B)).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_closedBall 0 (B/2))).const_mul (514:ℝ)
  refine (window_integral hψ H a hb).trans (two_estimate hB hl ht hK ?_ he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 514))
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hi' ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  rw [window_eq hψ]
  unfold sample
  linarith only [mul_le_mul_of_nonneg_right (window_weight H hB hx)
    (paired_nonneg hψ a B _ (mapped_unit H B x)).1]

end CLRT.Chart
