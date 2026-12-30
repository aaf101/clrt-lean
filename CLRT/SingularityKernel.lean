module

public import CLRT.SingularityParameterDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CLRT.Singularity

/-- `lem:singularity`. On positive real bases the manuscript's complex
powers factor into the single exponential with the perturbed phase. -/
theorem kernel_eq (f s ω a : ℂ → ℂ) {P v : ℝ} (hP : 0 < P) (hv : 0 < v) (z : ℂ) :
    Complex.exp (f z * (P:ℂ)) * (v:ℂ) ^ (s z) * (P:ℂ) ^ (-ω z) * a z =
      a z * Complex.exp ((P:ℂ) * parameterPhase f s ω P v z) := by
  have hP' := Complex.ofReal_ne_zero.mpr hP.ne'
  have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [Complex.cpow_def_of_ne_zero hv', Complex.cpow_def_of_ne_zero hP',
    ← Complex.ofReal_log hv.le, ← Complex.ofReal_log hP.le, ← Complex.exp_add,
    ← Complex.exp_add, mul_comm _ (a z)]
  congr 2
  unfold parameterPhase
  field_simp
  ring

end CLRT.Singularity
