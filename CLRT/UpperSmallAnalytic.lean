module

public import CLRT.RateUpper
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Analytic power profiles along a mean direction

The law of the second column may be held fixed at any mean. Reweighting
by the test's rejection probability gives a finite measure dominated
by the Gaussian product law. Its complex moment generating function
extends the power profile after a Gaussian normalization.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT.Upper

variable {k : ℕ}

private def rejectedMass (m : Fin k → ℝ) (ψ : Test (Columns k)) : Measure (Columns k) :=
  (columnsLaw 0 m).withDensity (fun p => ENNReal.ofReal (ψ.reject p))

private theorem mass_le (m : Fin k → ℝ) (ψ : Test (Columns k)) :
    rejectedMass m ψ ≤ columnsLaw 0 m := by
  calc
    _ ≤ (columnsLaw 0 m).withDensity 1 :=
      withDensity_mono (ae_of_all _ (fun p => ENNReal.ofReal_le_one.mpr (ψ.bounds p).2))
    _ = _ := withDensity_one

private theorem mgf_power (u : Fin k → ℝ) (hu : colSq u = 1) (m : Fin k → ℝ)
    (ψ : Test (Columns k)) (a : ℝ) :
    Real.exp (-(a^2/2)) * mgf (Oracle.X u) (rejectedMass m ψ) a =
      ∫ p, ψ.reject p ∂columnsLaw (a • u) m := by
  rw [mgf,rejectedMass,integral_withDensity_eq_integral_toReal_smul ψ.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),← integral_const_mul,
    Oracle.projected_tilt u hu]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [ENNReal.toReal_ofReal (ψ.bounds p).1,smul_eq_mul,sub_eq_add_neg,Real.exp_add]
  ring

private def extension (u m : Fin k → ℝ) (ψ : Test (Columns k)) (z : ℂ) :=
  Complex.exp (-(z^2/2)) * complexMGF (Oracle.X u) (rejectedMass m ψ) z

private theorem entire (u m : Fin k → ℝ) (ψ : Test (Columns k)) :
    Differentiable ℂ (extension u m ψ) := by
  have he : integrableExpSet (Oracle.X u) (rejectedMass m ψ) = univ :=
    eq_univ_of_forall fun a => (Oracle.integrable_exp u m a).mono_measure (mass_le m ψ)
  intro z
  have hh : AnalyticAt ℂ (complexMGF (Oracle.X u) (rejectedMass m ψ)) z :=
    analyticAt_complexMGF (by rw [he,interior_univ]; exact mem_univ _)
  exact DifferentiableAt.mul
    (show DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(z^2/2))) z by fun_prop)
    hh.differentiableAt

private theorem profile_real (u : Fin k → ℝ) (hu : colSq u = 1) (m : Fin k → ℝ)
    (ψ : Test (Columns k)) (a : ℝ) :
    extension u m ψ a = ↑(∫ p, ψ.reject p ∂columnsLaw (a • u) m) := by
  rw [extension,complexMGF_ofReal,← mgf_power u hu]
  push_cast
  rfl

private theorem profile_bound (u : Fin k → ℝ) (hu : colSq u = 1) (m : Fin k → ℝ)
    (ψ : Test (Columns k)) (z : ℂ) :
    ‖extension u m ψ z‖ ≤ Real.exp (z.im^2/2) := by
  have he : (-(z^2/2)).re = z.im^2/2 + -(z.re^2/2) := by
    simp only [Complex.neg_re,Complex.div_ofNat_re,pow_two,Complex.mul_re]
    ring
  have h : (∫ p, ψ.reject p ∂columnsLaw (z.re • u) m) ≤ 1 :=
    (power_mem (fun _ : Unit => columnsLaw (z.re • u) m) ψ ()).2
  rw [extension,norm_mul,Complex.norm_exp,he,Real.exp_add,mul_assoc]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left norm_complexMGF_le_mgf (Real.exp_pos _).le).trans
    ((mgf_power u hu m ψ z.re).trans_le h)

/-- `sec:logproof`, small shifts in `eq:uniformsharp`. Any power difference
extends to an entire function in the first shift, with a bound independent
of the direction, second mean, and both tests. -/
theorem analytic_gain (u : Fin k → ℝ) (hu : colSq u = 1) (m : Fin k → ℝ)
    (ψ φ : Test (Columns k)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ a : ℝ, f a = ↑(Rates.gain (columnsLaw (a • u) m) ψ φ)) ∧
      ∀ z : ℂ, ‖f z‖ ≤ 2 * Real.exp (z.im^2/2) := by
  refine ⟨extension u m ψ - extension u m φ,(entire u m ψ).sub (entire u m φ),?_,?_⟩
  · intro a
    rw [Pi.sub_apply,profile_real u hu,profile_real u hu,Rates.gain,Complex.ofReal_sub]
  · intro z
    rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (profile_bound u hu m ψ z) (profile_bound u hu m φ z))

end CLRT.Upper
