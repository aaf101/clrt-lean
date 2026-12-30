module

public import CLRT.PolarReorderDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CLRT.Polar
open Conditional (gaussian)
variable {k n : ℕ}

private theorem exp_int (ψ : Test (Columns k)) (T m : Fin k → ℝ) :
    Integrable (fun S => ψ.reject (S,T) * exp (colDot m S)) (gaussian 0) := by
  exact (integrable_exp_dot m).bdd_mul (c := 1)
    (ψ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun S => by
      rw [norm_eq_abs,abs_of_nonneg (ψ.bounds (S,T)).1]
      exact (ψ.bounds (S,T)).2)

private theorem neg_dot (m S : Fin k → ℝ) :
    colDot (-m) S = -colDot m S := by simp [colDot]

theorem paired_integrable (m : Fin k → ℝ) :
    Integrable (fun S => cosh (colDot m S)) (gaussian 0) := by
  simp only [cosh_eq,← neg_dot]
  exact ((integrable_exp_dot m).add (integrable_exp_dot (-m))).div_const _

/-- On even tests the Gaussian likelihood ratio may be averaged over
the signs of S. This holds before imposing the rank-one restriction. -/
theorem paired (ψ : Test (Columns k)) (he : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T))
    (m T : Fin k → ℝ) :
    (∫ S, ψ.reject (S,T) ∂gaussian m) =
      exp (-(colSq m)/2) * ∫ S, ψ.reject (S,T) * cosh (colDot m S) ∂gaussian 0 := by
  have hm : Measurable (fun S => ψ.reject (S,T)) :=
    ψ.measurable.comp (measurable_id.prodMk measurable_const)
  have hn : (gaussian 0).map (fun S : Fin k → ℝ => -S) = gaussian 0 :=
    rotate_gaussian (LinearIsometryEquiv.neg ℝ (E := Vec k))
  have hg : Measurable (fun S => ψ.reject (S,T) * exp (colDot m S)) :=
    hm.mul (by unfold colDot; fun_prop)
  have h := integral_map_of_stronglyMeasurable (μ := gaussian 0)
    (show Measurable (fun S : Fin k → ℝ => -S) by fun_prop) hg.stronglyMeasurable
  rw [hn] at h
  have hv (S : Fin k → ℝ) : colDot m (-S) = colDot (-m) S := by simp [colDot]
  simp only [he,hv] at h
  rw [column_tilt _ hm]
  simp only [cosh_eq,← neg_dot,← mul_div_assoc,mul_add,integral_div,
    integral_add (exp_int ψ T m) (exp_int ψ T (-m)),← h]
  ring

def tilt (m : Fin k → ℝ) (p : (Fin k → ℝ) × ℝ) := cosh (colDot m (compose p))

theorem tilt_integrable (m : Fin (n+1) → ℝ) :
    Integrable (tilt m) ((directions (n+1)).prod (chiSqLaw (n+1))) := by
  have hp : MeasurePreserving compose ((directions (n+1)).prod (chiSqLaw (n+1)))
      (gaussian 0) := ⟨compose_measurable,gaussian_law 0⟩
  exact (hp.integrable_comp (paired_integrable m).aestronglyMeasurable).mpr
    (paired_integrable m)

theorem tilt_mono (m u : Fin k → ℝ) : MonotoneOn (fun q => tilt m (u,q)) (Ici 0) := by
  intro q _ r _ h
  have he (x : ℝ) : tilt m (u,x) = cosh (sqrt x * colDot m u) := by
    unfold tilt compose colDot
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact congrArg cosh (Finset.sum_congr rfl fun _ _ => by ring)
  change tilt m (u,q) ≤ tilt m (u,r)
  rw [he,he,cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (abs_nonneg _)

theorem ordered_weight (ψ : Test (Columns (n+1))) (u T m : Fin (n+1) → ℝ)
    (hu : colSq u = 1) (hi : Integrable (fun q => tilt m (u,q)) (chiSqLaw (n+1))) :
    (∫ q, ψ.reject (sqrt q • u,T) * tilt m (u,q) ∂chiSqLaw (n+1)) ≤
      ∫ q, (ordered ψ).reject (sqrt q • u,T) * tilt m (u,q) ∂chiSqLaw (n+1) := by
  have h := Rearrange.upper_gain _ (chiSqLaw_tail_strict n)
    (Rearrange.sectionTest (radial ψ) (u,T)) hi (tilt_mono m u)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine integral_congr_ae ((chi_positive n).mono fun q hq => ?_)
    simp only [Rearrange.inside,Rearrange.sectionTest,radial,indicator_of_mem
      (show q ∈ Ioi (0:ℝ) from hq)]
  · exact integral_congr_ae ((chi_positive n).mono fun q hq =>
      congrArg (fun r => r * tilt m (u,q)) (ordered_eval ψ u T hu hq).symm)

end CLRT.Polar

