module

public import CLRT.ABCDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the common angular factor in `eq:ABC`

An integrand vanishing at least linearly at zero angle cancels
the potentially nonintegrable power in the amplitude.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Kummer
namespace CLRT.ABC

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {D v : ℝ} {s ω : ℂ} {w : ℕ → ℝ → ℂ}

theorem joint_mem (D v : ℝ) (μ : Measure X) [SFinite μ] :
    ∀ᵐ p ∂joint D v μ, p.1 ∈ Ioc (0:ℝ) D ∧ p.2.1 ∈ Ioc (0:ℝ) v :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)))

private theorem ampl_measurable (hd : 0 ≤ D) (hv : 0 ≤ v)
    (hc : ContinuousOn (fun p : ℝ × ℝ => amplitude s (fun m => w m p.1) p.2)
      (Icc 0 D ×ˢ Icc 0 v)) :
    AEMeasurable (fun p => amplitude s (fun m => w m p.1) p.2.1) (joint D v μ) := by
  let clip (p : ℝ × ℝ) := (max 0 (min D p.1), max 0 (min v p.2))
  have hi (p : ℝ × ℝ) : clip p ∈ Icc (0:ℝ) D ×ˢ Icc (0:ℝ) v :=
    ⟨⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩,
      ⟨le_max_left _ _,max_le hv (min_le_left _ _)⟩⟩
  have h := hc.comp_continuous (f := clip) (by unfold clip; fun_prop) hi
  refine (h.measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aemeasurable.congr ?_
  filter_upwards [joint_mem D v μ] with p hp
  simp only [Function.comp_apply,clip,min_eq_right hp.1.2,max_eq_right hp.1.1.le,
    min_eq_right hp.2.2,max_eq_right hp.2.1.le]

theorem factor_measurable (hd : 0 ≤ D) (hv : 0 ≤ v)
    (hc : ContinuousOn (fun p : ℝ × ℝ => amplitude s (fun m => w m p.1) p.2)
      (Icc 0 D ×ˢ Icc 0 v)) :
    AEMeasurable (fun p => factor s ω w p.1 p.2.1) (joint D v μ) := by
  unfold factor
  refine AEMeasurable.mul ?_ (ampl_measurable hd hv hc)
  exact Measurable.aemeasurable (by fun_prop)

private theorem factor_estimate {B ξ x H : ℝ} {y : ℂ} (hξ : 0 < ξ) (hx : 0 < x)
    (hB : ‖amplitude s (fun m => w m ξ) x‖ ≤ B)
    (hy : ‖y‖ ≤ x * H) :
    ‖factor s ω w ξ x * y‖ ≤ B * (ξ^(ω.re-1) * (x^s.re * H)) := by
  have hB' := (norm_nonneg _).trans hB
  rw [factor,norm_mul,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hξ,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.sub_re,Complex.one_re]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hy
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub_one hx.ne']
  calc
    _ = ξ^(ω.re-1) * ((x^s.re / x * x) * H) * B := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hx.ne', mul_comm _ B]

/-- `eq:ABC`. Integrate the common factor against any kernel with a
linear bound at angle zero and an integrable envelope in the last coordinate. -/
theorem factor_integrable (hd : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hs : -1 < s.re)
    (hω : 0 < ω.re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => amplitude s (fun m => w m p.1) p.2)
      (Icc 0 D ×ˢ Icc 0 v)) {g : ℝ × ℝ × X → ℂ} (hm : Measurable g) {F : X → ℝ}
    (hi : Integrable F μ)
    (hb : ∀ ξ ∈ Ioc (0:ℝ) D, ∀ x ∈ Ioc (0:ℝ) v, ∀ u : X, ‖g (ξ,x,u)‖ ≤ x * F u) :
    Integrable (fun p => factor s ω w p.1 p.2.1 * g p) (joint D v μ) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
    (show -1 < ω.re-1 by linarith)).1
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v) hs).1
  refine ((h₁.mul_prod (h₂.mul_prod hi)).const_mul B).mono'
    ((factor_measurable hd.1.le hv.1.le hc).mul hm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [joint_mem D v μ] with p hp
  exact factor_estimate hp.1.1 hp.2.1
    (hB (p.1,p.2.1) ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩)
    (hb p.1 hp.1 p.2.1 hp.2 p.2.2)

end CLRT.ABC
