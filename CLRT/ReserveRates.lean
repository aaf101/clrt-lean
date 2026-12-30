module

public import CLRT.Reserve
public import CLRT.HighRate
public import CLRT.Fisher

/-! Invariant and average rates in `thm:rates` above the threshold. -/

@[expose] public section
open Set
namespace CLRT.High

/-- The lower and upper rates for invariant gains, average gains,
and expected length reduction. The three lower rates share one test. -/
theorem invariant_rates (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) :
    ∃ ψ d, RatesAt n hα ψ d :=
  rates_of_inputs (CLRT.Fisher.invariant_bound n hα) (CLRT.Reserve.invariant_lower n hα ht)

end CLRT.High
