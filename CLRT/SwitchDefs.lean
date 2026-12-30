module

public import CLRT.FirstLimitCritical
public import CLRT.OracleAngularLimitDefs
public import CLRT.Rates
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Switch
open Oracle

/-- `prop:switch`. The two-sided LM rule. Its value when T is zero
uses the zero projection and has no effect under any of the laws. -/
def lm (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Test (Columns k) where
  reject p := if (zStar hα)^2 < (colDot (lineUnit p.2) p.1)^2 then 1 else 0
  measurable := by
    refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    unfold lineUnit colSq colDot
    fun_prop
  bounds _ := by split <;> simp

/-- `prop:switch`. CDF of the squared standard normal, defined on the
whole real line, including negative thresholds. -/
def F (x : ℝ) := (chiSqLaw 1).real (Iic x)

/-- `prop:switch`. The derivative of the CDF at positive arguments. -/
def f₁ := deriv F

/-- `prop:switch`. The leading coefficient of null disagreement for k=n+2. -/
def constant (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :=
  (zStar hα)^2 * f₁ ((zStar hα)^2) * (∫ d, |d - ((n:ℝ)+1)| ∂chiSqLaw (n+1))

/-- `prop:switch`. Disagreement integrated over the independent
residual in the first column at a given squared second-column length. -/
def conditional (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :=
  ∫ d, |F (Rates.boundary (knownCritical n α) q d) - F ((zStar hα)^2)| ∂chiSqLaw (n+1)

/-- `prop:switch`. The projected coordinate is the score statistic y
written using the observed cross product and second-column norm. -/
theorem lm_reject {k : ℕ} {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (S T : Fin k → ℝ) :
    (lm k hα).reject (S,T) =
      if (zStar hα)^2 < (colDot S T)^2 / colSq T then 1 else 0 := by
  have he : colDot (lineUnit T) S = (Real.sqrt (colSq T))⁻¹ * colDot S T := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [lm,he,mul_pow,inv_pow,Real.sq_sqrt ht,div_eq_inv_mul]

end CLRT.Switch
