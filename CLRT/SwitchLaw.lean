module

public import CLRT.SwitchDefs
public import CLRT.OracleConditional
public import CLRT.Small
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.Switch
open Oracle Conditional

variable {n : ℕ}

private theorem residual_law (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian 0).map (perp v) = chiSqLaw n := by
  have he : perp v = fun s => projectionResidual (v,s) := by
    funext s
    have hd : colDot s v = colDot v s := by simp [colDot,mul_comm]
    simp only [perp,projectionResidual,statistic,hv,hd,div_one]
  ext A hA
  rw [Measure.map_apply (by unfold perp colDot colSq; fun_prop) hA,he]
  exact projectionResidual_fixed v (by rw [hv]; exact zero_lt_one) hA

private theorem joint_null (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian 0).map (fun s => (colDot v s,perp v s)) =
      (gaussianReal 0 1).prod (chiSqLaw n) := by
  rw [projected_pair_law v 0 hv,residual_law v hv]
  simp [colDot]

/-- `prop:switch`. Under the null, the squared projection onto a fixed
line and the residual have independent chi-square distributions. -/
theorem joint_squares (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian 0).map (fun s => ((colDot v s)^2,perp v s)) =
      (chiSqLaw 1).prod (chiSqLaw n) := by
  have hg : Measurable (fun s => (colDot v s,perp v s)) := by
    unfold perp colDot colSq
    fun_prop
  have hf : Measurable (fun x : ℝ => x^2) := by fun_prop
  rw [chiSqLaw_one,← Measure.map_id (μ := chiSqLaw n),Measure.map_prod_map _ _ hf measurable_id,
    ← joint_null v hv,Measure.map_map (hf.prodMap measurable_id) hg]
  rfl

/-- `prop:switch`. At second-column mean Ru the law of q is that of
(R+Y)²+W. This identity holds at every R and makes independence of the
direction exact, before taking limits. -/
theorem q_law (u : Fin (n+1) → ℝ) (hu : colSq u = 1) (R : ℝ) :
    (gaussian (R • u)).map colSq =
      ((gaussianReal 0 1).prod (chiSqLaw n)).map (fun p => (R+p.1)^2+p.2) := by
  have he : (colSq ∘ (fun t => R • u + t)) =
      (fun p : ℝ × ℝ => (R+p.1)^2 + p.2) ∘ (fun s => (colDot u s,perp u s)) := by
    funext s
    have hf : R • u + s = fitColumn u s R 1 := by
      funext i
      simp [fitColumn]
    simp only [Function.comp_apply,hf,fitColumn_sq,hu,perp]
    ring
  rw [← shifted_gaussian (R • u),Measure.map_map (by unfold colSq; fun_prop) (by fun_prop),
    he,← Measure.map_map (by fun_prop) (by unfold perp colDot colSq; fun_prop),joint_null u hu]

end CLRT.Switch
