module

public import CLRT.PlugQuadratic
public import CLRT.PlugLikelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {d c γ : ℝ} {P : Pair (k+m)} {τ φ : Test Mat}

/-- `eq:flagexchange` and `eq:flagcov`. Absolute integrability of the
angular comparison follows from that of the two likelihoods. -/
theorem flag_change (hk : 2 ≤ k) (hm : 2 ≤ m) (j : Fin k)
    (hc : 0 < c)
    (hx : ∀ F : Mat → ℝ, Continuous F → Integrable F (betaLaw k m) →
      (∫ K, (τ.reject K - φ.reject K) * F K ∂betaLaw k m) = c * shiftDiff P d F)
    (a b : ℝ) {u : Fin k → ℝ} (hu : colSq u = 1) :
    let ν := (columnsLaw (a • u) (b • u)).prod (columnsLaw (0:Fin m → ℝ) 0)
    let D := angularDiff (k+m) P.r a b (noisyF P d j)
    Integrable D (bartLaw (k+m)) ∧
      (∫ p, τ.reject (gram p) ∂ν) - (∫ p, φ.reject (gram p) ∂ν) =
        exp (-(a^2+b^2)/2) * (c * ∫ q, D q ∂bartLaw (k+m)) := by
  let _ := beta_probability hk hm
  let J := fun (ψ : Test Mat) q => ∫ K, ψ.reject K * flag j a b q K ∂betaLaw k m
  have hj (ψ : Test Mat) : Integrable (J ψ) (bartLaw (k+m)) :=
    (flag_test_integrable hk hm j a b ψ).integral_prod_left
  let G := angularDiff (k+m) P.r a b (noisyF P d j)
  have he : (J τ - J φ) =ᵐ[bartLaw (k+m)] fun q => c * G q := by
    filter_upwards [(flag_integrable hk hm j a b).prod_right_ae] with q hq
    simp only [Pi.sub_apply,J,G,←shift_flag P d j a b q,
      ← hx _ (flag_cont j a b q) hq]
    rw [←integral_sub (τ.mul_integrable hq) (φ.mul_integrable hq)]
    exact integral_congr_ae (ae_of_all _ fun K => (sub_mul _ _ _).symm)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') G).mp
    (((hj τ).sub (hj φ)).congr he),?_⟩
  rw [flaglik hk hm j a b hu,flaglik hk hm j a b hu,←mul_sub,
    ←integral_sub (hj τ) (hj φ),← integral_const_mul c]
  exact congrArg (exp (-(a^2+b^2)/2) * ·) (integral_congr_ae he)

end CLRT.Plug
