module
public import CLRT.RateUpper
public import CLRT.FirstPairBand
public import CLRT.AnnulusCoefficient
import all CLRT.FirstPairBand
import all CLRT.AnnulusCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise and distributional comparisons following `thm:rates`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Rates
open FirstOrder Inversion

/-- The curvature formula following `thm:rates`, with a fourth-order remainder
at every limiting normal critical value. -/
theorem ratio_expansion (z : ℝ) :
    (fun a : ℝ => Real.exp (-(a^2)/2)*Real.cosh (a*z) - 1 - (z^2-1)/2*a^2)
      =O[𝓝 0] (fun a => a^4) := by
  obtain ⟨g,hg,he,h,hc⟩ := Annulus.factor_two z
  obtain ⟨f,hf,_,hh,_⟩ := Annulus.even_factor (f := fun a => g a - g 0)
    (fun a => (hg a).sub analyticAt_const) (by simp [he]) (by simp)
  apply Asymptotics.IsBigO.of_bound (‖f 0‖+1)
  filter_upwards [(hf 0).continuousAt.norm.eventually (gt_mem_nhds
    (show ‖f 0‖ < ‖f 0‖+1 by linarith))] with a ha
  change ‖Annulus.coeff z 0 a - (z^2-1)/2*a^2‖ ≤ _
  rw [h,←hc,mul_comm (g 0),←mul_sub,hh,mul_comm _ (f a),norm_mul,norm_mul,norm_pow,norm_pow]
  convert mul_le_mul_of_nonneg_right ha.le (sq_nonneg (‖a‖^2)) using 1 <;> ring


/-- The mass calculation following `thm:rates`. This applies to every bounded
Borel set J, including any choice of endpoints of an interval. -/
theorem coefficient_window (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ β, 0 ≤ w β) (hc : ContinuousAt w C.β₀)
    {J : Set ℝ} (hm : MeasurableSet J) (hb : Bornology.IsBounded J) :
    Tendsto (fun R : ℝ => R * ∫ β in {β : ℝ | R*(coefficient C β).1 ∈ J}, w β)
      atTop (𝓝 ((|C.r₂/C.r₁| * w C.β₀) * volume.real J)) := by
  obtain ⟨H,hH⟩ := hb.exists_norm_le
  have hJ : J ⊆ Icc (-H) H := fun x hx => abs_le.mp (by
    simpa only [Real.norm_eq_abs] using hH x hx)
  obtain ⟨ε,B,p,hd⟩ := coefficient_density C hw hn hc
  let F := J.indicator (fun _ => (1:ℝ))
  have hF (a : ℝ) : ‖F a‖ ≤ 1 := by
    by_cases ha : a ∈ J <;> simp [F,ha]
  have ht := band_profile hd (fun a _ => F a) F (fun _ => measurable_const.indicator hm)
    (fun h _ => hF h) (fun _ => tendsto_const_nhds) H
  unfold F at ht
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hJ,setIntegral_const,
    smul_eq_mul,mul_one,hd.value] at ht
  refine ht.congr fun R => ?_
  let E := {β : ℝ | R*(coefficient C β).1 ∈ J}
  have hE : MeasurableSet E := (measurable_const.mul
    (coefficient_continuous C).measurable.fst) hm
  have hs : E ⊆ fixedBand C R H := fun β hβ => abs_le.mpr (hJ hβ)
  have he (β) : J.indicator (fun _ => (1:ℝ)) (R*(coefficient C β).1) * w β =
      E.indicator w β := by
    simp [E,Set.indicator,ite_mul]
  simp_rw [he]
  rw [setIntegral_indicator hE,inter_eq_self_of_subset_right hs]


/-- For any fixed false structural coefficient in `sec:rates`, every feasible
rule has an exponentially small gain at all directions as the signal grows. -/
theorem fixed_coefficient (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {β : ℝ} (hβ : β ≠ C.β₀) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ ψ, feasible C n hα ψ → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      gain (columnsLaw ((R*(coefficient C β).1) • u) ((R*(coefficient C β).2) • u))
        ψ (clrtLevel n hα).1 ∈ Icc 0 (K * Real.exp (-γ*R^2) / R^2) := by
  have hx : (coefficient C β).1 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero C.hr₁) (sub_ne_zero.mpr hβ))
      (axisNorm_pos C β).ne'
  obtain ⟨K,γ,hK,hγ,h⟩ := Oracle.corollary_four_pointwise n hα
  refine ⟨K,γ*(coefficient C β).1^2,hK,mul_pos hγ (sq_pos_of_ne_zero hx),?_⟩
  intro R hR ψ hf u hu
  have he : R^2 = (R*(coefficient C β).1)^2 + (R*(coefficient C β).2)^2 := by
    rw [mul_pow,mul_pow,← mul_add,coefficient_unit,mul_one]
  obtain ⟨h₁,h₂,h₃⟩ := h C ψ hf _ _ _ u hu hR he
  rw [show -(γ*(coefficient C β).1^2)*R^2 = -γ*(R*(coefficient C β).1)^2 by ring]
  exact ⟨h₁,h₂.trans h₃⟩

end CLRT.Rates
