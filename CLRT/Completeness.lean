module

public import CLRT.Shift
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace CLRT
open Conditional (gaussian)

variable {k : ℕ}

private def weighted (f : Test (Fin k → ℝ)) : Measure (Fin k → ℝ) :=
  (gaussian 0).withDensity (fun x => ENNReal.ofReal (f.reject x))

private lemma weighted_le (f : Test (Fin k → ℝ)) : weighted f ≤ gaussian 0 := by
  calc
    weighted f ≤ (gaussian 0).withDensity 1 :=
      withDensity_mono (ae_of_all _ (fun x => ENNReal.ofReal_le_one.mpr (f.bounds x).2))
    _ = gaussian 0 := withDensity_one

private instance (f : Test (Fin k → ℝ)) : IsFiniteMeasure (weighted f) :=
  isFiniteMeasure_of_le _ (weighted_le f)

private lemma weighted_integral (f : Test (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ) :
    (∫ x, g x ∂weighted f) = ∫ x, f.reject x * g x ∂gaussian 0 := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul f.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [ENNReal.toReal_ofReal (f.bounds x).1, smul_eq_mul])

private lemma linear_dot (L : StrongDual ℝ (Fin k → ℝ)) (t : ℝ) (x : Fin k → ℝ) :
    t * L x = colDot (fun i => t * L (Pi.single i 1)) x := by
  have he : ∑ i, L (Pi.single i 1) * x i = L x := by
    calc
      _ = ∑ i, L (Pi.single i (x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  unfold colDot
  simp only [mul_assoc, ← Finset.mul_sum, he]

private lemma weighted_exp_set (f : Test (Fin k → ℝ)) (L : StrongDual ℝ (Fin k → ℝ)) :
    integrableExpSet L (weighted f) = univ := by
  apply eq_univ_of_forall
  intro s
  change Integrable (fun x => Real.exp (s * L x)) (weighted f)
  rw [show (fun x => Real.exp (s * L x)) =
      (fun x => Real.exp (colDot (fun i => s * L (Pi.single i 1)) x)) from
    funext (fun x => congrArg Real.exp (linear_dot L s x))]
  exact (integrable_exp_dot _).mono_measure (weighted_le f)

private lemma weighted_mgf (f g : Test (Fin k → ℝ))
    (h : ∀ m : Fin k → ℝ, (∫ x, f.reject x ∂gaussian m) = ∫ x, g.reject x ∂gaussian m)
    (L : StrongDual ℝ (Fin k → ℝ)) : mgf L (weighted f) = mgf L (weighted g) := by
  funext s
  let m := fun i => s * L (Pi.single i 1)
  specialize h m
  rw [column_tilt _ f.measurable, column_tilt _ g.measurable] at h
  unfold mgf
  rw [show (fun x => Real.exp (s * L x)) = (fun x => Real.exp (colDot m x)) from
    funext (fun x => congrArg Real.exp (linear_dot L s x)), weighted_integral, weighted_integral]
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

private lemma weighted_eq (f g : Test (Fin k → ℝ))
    (h : ∀ m : Fin k → ℝ, (∫ x, f.reject x ∂gaussian m) = ∫ x, g.reject x ∂gaussian m) :
    weighted f = weighted g := by
  apply Measure.ext_of_charFunDual
  funext L
  have hm := weighted_mgf f g h L
  have hz : weighted f = 0 ↔ weighted g = 0 := by
    have ht := congrFun hm 0
    rw [mgf_zero', mgf_zero'] at ht
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, ht]
  have he : complexMGF L (weighted f) Complex.I = complexMGF L (weighted g) Complex.I :=
    eqOn_complexMGF_of_mgf' hm hz (by simp [weighted_exp_set])
  simpa only [charFunDual_apply, complexMGF, mul_comm Complex.I] using he

/-- `prop:conditional`. Bounded completeness of the Gaussian location family.
Two rejection functions with equal expectations at every mean coincide almost surely
under the centered Gaussian. -/
theorem gaussian_complete (f g : Test (Fin k → ℝ))
    (h : ∀ m : Fin k → ℝ, (∫ x, f.reject x ∂gaussian m) = ∫ x, g.reject x ∂gaussian m) :
    f.reject =ᵐ[gaussian 0] g.reject := by
  have hd := (withDensity_eq_iff_of_sigmaFinite (μ := gaussian (0 : Fin k → ℝ))
    f.measurable.ennreal_ofReal.aemeasurable g.measurable.ennreal_ofReal.aemeasurable).mp
      (weighted_eq f g h)
  filter_upwards [hd] with x hx
  simpa only [ENNReal.toReal_ofReal (f.bounds x).1, ENNReal.toReal_ofReal (g.bounds x).1]
    using congrArg ENNReal.toReal hx

end CLRT

