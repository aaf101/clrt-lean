module

public import CLRT.SwapGaussian
public import CLRT.Mixture
public import CLRT.Rates
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace CLRT.Swap
open Conditional (gaussian)

private theorem difference_integrable {k : ℕ} (ψ φ : Test Data) (m n : Fin k → ℝ) :
    Integrable (fun p => (asTest ψ k).reject p - (asTest φ k).reject p)
      ((gaussian m).prod (gaussian n)) :=
  ((asTest ψ k).integrable (columnsLaw m n)).sub ((asTest φ k).integrable _)

/-- `sec:logproof`. Integrating a bound on the absolute conditional
power change yields the nuisance-mean exponential rate, with no
dependence on the unit direction. -/
theorem integrate_loss {k : ℕ} (ψ φ : Test Data) (m u : Fin k → ℝ) (hu : colSq u = 1)
    (a b : ℝ) (ha : m = a • u) {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (h : ∀ T : Fin k → ℝ, |∫ S, ((asTest ψ k).reject (S,T) - (asTest φ k).reject (S,T))
      ∂gaussian m| ≤ K * Real.exp (-s * colSq T)) :
    |meanPower ψ a b u - meanPower φ a b u| ≤ K * Real.exp (-(s/(1+2*s))*b^2) := by
  subst m
  have hi := difference_integrable ψ φ (a • u) (b • u)
  rw [meanPower,meanPower,← integral_sub ((asTest ψ _).integrable _)
    ((asTest φ _).integrable _),columnsLaw,integral_prod_symm _ hi]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.integral_prod_right.abs
    ((exp_q_integrable (b • u) hs).const_mul K) h).trans ?_)
  rw [integral_const_mul,exp_q _ hs,colSq_smul,hu,mul_one]
  apply mul_le_mul_of_nonneg_left _ hK
  refine mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (by positivity) ?_)
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

/-- `sec:logproof`. The conditional disagreement on the retained strip
gives a lower bound uniform over every null direction. -/
theorem integrate_diff {k : ℕ} (ψ φ : Test Data) (q₀ : ℝ) {s K : ℝ}
    (hs : 0 < s) (hK : 0 < K)
    (h : ∀ T : Fin k → ℝ, q₀ ≤ colSq T → K * Real.exp (-s * colSq T) ≤
      ∫ S, |(asTest ψ k).reject (S,T) - (asTest φ k).reject (S,T)| ∂gaussian 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin k → ℝ, colSq u = 1 →
      c * Real.exp (-(s/(1+2*s))*R^2) ≤
        Rates.disagreement (columnsLaw 0 (R • u)) (asTest ψ k) (asTest φ k) := by
  obtain ⟨c,hc,hh⟩ := tail_q k q₀ hs
  refine ⟨K*c,mul_pos hK hc,?_⟩
  filter_upwards [hh] with R hR
  intro u hu
  have hi := (difference_integrable ψ φ 0 (R • u)).abs
  have hm : MeasurableSet {T : Fin k → ℝ | q₀ ≤ colSq T} :=
    measurableSet_le measurable_const (by unfold colSq; fun_prop)
  rw [mul_assoc,Rates.disagreement,columnsLaw,integral_prod_symm _ hi]
  refine (mul_le_mul_of_nonneg_left (hR u hu) hK.le).trans ?_
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((exp_q_integrable (R • u) hs).const_mul K).integrableOn
    hi.integral_prod_right.integrableOn hm h).trans ?_
  exact setIntegral_le_integral hi.integral_prod_right
    (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)

end CLRT.Swap
