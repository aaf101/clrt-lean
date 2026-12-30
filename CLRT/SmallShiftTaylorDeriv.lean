module
public import CLRT.UpperSmallAnalytic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix J.6. Taylor interpolation at small shifts. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace CLRT.Upper.SmallShift

private theorem restrict_deriv {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m : ℕ) :
    Differentiable ℂ (iteratedDeriv m F) ∧
    iteratedDeriv m (fun t : ℝ => (F t).re) =
      (fun t : ℝ => (iteratedDeriv m F t).re) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih.2]
    exact ⟨ih.1.deriv,funext (fun t => (ih.1 (t:ℂ)).hasDerivAt.real_of_complex.deriv)⟩

/-- The identity covariance gives a bound independent of the evaluation
point, both means, the test, and the number of instruments. -/
theorem derivative_bound {k : ℕ} (u : Fin k → ℝ) (hu : colSq u = 1) (b : ℝ)
    (ψ φ : Test (Columns k)) :
    let f := fun x : ℝ => Rates.gain (columnsLaw (x • u) (b • u)) ψ φ
    ContDiff ℝ ∞ f ∧
    ∀ m : ℕ, ∀ x : ℝ, |iteratedDeriv m f x| ≤ m.factorial * (2*Real.exp 1) := by
  intro f
  obtain ⟨F,hF,hf,hB⟩ := analytic_gain u hu (b • u) ψ φ
  have he : f = (fun t : ℝ => (F t).re) := by
    funext t
    rw [hf]
    rfl
  rw [he]
  refine ⟨Complex.reCLM.contDiff.comp
    ((hF.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff),?_⟩
  intro m x
  have hb (z : ℂ) (hz : z ∈ sphere (x:ℂ) 1) : ‖F z‖ ≤ 2 * Real.exp 1 := by
    have hi := Complex.abs_im_le_norm (z - (x:ℂ))
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,← dist_eq_norm_sub,mem_sphere.mp hz] at hi
    apply (hB z).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [(abs_le.mp hi).1,(abs_le.mp hi).2])) (by norm_num)
  rw [(restrict_deriv hF m).2]
  apply (Complex.abs_re_le_norm _).trans
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    zero_lt_one hF.diffContOnCl hb

end CLRT.Upper.SmallShift

