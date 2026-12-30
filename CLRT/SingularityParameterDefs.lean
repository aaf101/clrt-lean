module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section

namespace CLRT.Singularity

/-- `lem:singularity`. The phase after the two power factors are included
inside the exponential, with large parameter P. -/
def parameterPhase (f s ω : ℂ → ℂ) (P v : ℝ) (z : ℂ) : ℂ :=
  f z + s z * Real.log v / P - ω z * Real.log P / P

end CLRT.Singularity
