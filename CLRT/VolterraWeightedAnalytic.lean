module

public import CLRT.AnalyticAverage
public import CLRT.VolterraIntegralWeight
import Mathlib.Tactic.Linarith

/-!
# Analytic averages with a moving complex exponent

In `eq:volterra`, a positive lower bound on the real part of the
exponent supplies an integrable envelope, even when the power itself
is singular at t = 0.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Volterra

/-- `eq:volterra`. Analytic dependence on the complex mixture scale
when both the exponent and the continuous factor depend on it. -/
theorem weighted_analytic {U : Set ℂ} (ho : IsOpen U) {ω : ℂ → ℂ} {a B : ℝ}
    (ha : 0 < a) (hw : AnalyticOnNhd ℂ ω U) (hb : ∀ z ∈ U, a ≤ (ω z).re)
    {f : ℂ → ℝ → ℂ} (hc : ∀ z ∈ U, ContinuousOn (f z) (Icc 0 1))
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z t) U)
    (hB : ∀ z ∈ U, ∀ t ∈ Ioc (0:ℝ) 1, ‖f z t‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z => ∫ t in (0:ℝ)..1, (t:ℂ)^(ω z-1)*f z t) U := by
  classical
  let I := Ioc (0:ℝ) 1
  let G := fun z : ℂ => fun t : ℝ => if z ∈ U ∧ t ∈ I then
    (t:ℂ)^(ω z-1)*f z t else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict I) := by
    by_cases hz : z ∈ U
    · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (weighted_integrable (ha.trans_le (hb z hz)) (hc z hz))
      refine hi.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (ite_eq_left ⟨hz,ht⟩).symm
    · simp only [G,hz,false_and,↓reduceIte]
      exact aestronglyMeasurable_const
  have hd (t : ℝ) : DifferentiableOn ℂ (fun z => G z t) U := by
    by_cases ht : t ∈ I
    · have hpow : DifferentiableOn ℂ (fun z => (t:ℂ)^(ω z-1)) U :=
        (hw.differentiableOn.sub (differentiableOn_const _)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
      exact (hpow.mul (hf t ht).differentiableOn).congr (fun _ hz => ite_eq_left ⟨hz,ht⟩)
    · exact (differentiableOn_const _).congr (fun _ _ => ite_eq_right (fun h => ht h.2))
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a-1)).mul_const B)
  have h : AnalyticOnNhd ℂ (fun z => ∫ t in I, G z t) U := by
    refine analytic_integral_on ho hm hd ?_
    intro z hz
    refine ⟨_,hi,U,ho.mem_nhds hz,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro w hu
    rw [show G w t = _ from ite_eq_left (show w ∈ U ∧ t ∈ I from ⟨hu,ht⟩),
      norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (sub_le_sub (hb w hu) le_rfl))
      (hB w hu t ht) (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h.congr ho (fun _ hz => setIntegral_congr_fun measurableSet_Ioc
    (fun _ ht => ite_eq_left ⟨hz,ht⟩))

end CLRT.Volterra
