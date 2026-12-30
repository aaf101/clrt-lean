module

public import CLRT.PlugGram
public import CLRT.SwitchLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent projection coordinates of the central scatter in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

private theorem projection_joint (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian 0).map (fun s => (colDot v s,perp v s)) =
      (gaussianReal 0 1).prod (chiSqLaw n) := by
  have hr : (gaussian 0).map (perp v) = chiSqLaw n := by
    have he : perp v = fun s => projectionResidual (v,s) := by
      funext s
      have hd : colDot s v = colDot v s := by simp [colDot,mul_comm]
      simp only [perp,projectionResidual,statistic,hv,hd,div_one]
    ext E hE
    rw [Measure.map_apply (by unfold perp colDot colSq; fun_prop) hE,he]
    exact projectionResidual_fixed v (by rw [hv]; exact zero_lt_one) hE
  rw [projected_pair_law v 0 hv,hr]
  simp [colDot]


def coords (p : Columns k) : Mat :=
  (colSq p.1,colDot (lineUnit p.1) p.2,perp (lineUnit p.1) p.2)

theorem coords_measurable (k : ℕ) : Measurable (coords (k := k)) := by
  unfold coords perp lineUnit colDot colSq
  fun_prop

/-- `sec:pluglik`. In the central experiment, the squared first norm,
signed projection and squared residual have independent χ², standard
Gaussian and χ² laws, respectively. -/
theorem coords_law (n : ℕ) :
    (columnsLaw (0 : Fin (n+1) → ℝ) 0).map coords = bartLaw (n+1) := by
  ext E hE
  have hq : Measurable (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  have hm := measurable_measure_prodMk_left
    (ν := (gaussianReal 0 1).prod (chiSqLaw n)) hE
  rw [Measure.map_apply (coords_measurable _) hE,columnsLaw,
    Measure.prod_apply ((coords_measurable _) hE),bartLaw,Nat.add_sub_cancel,
    Measure.prod_apply hE,chiSqLaw,lintegral_map hm hq]
  refine lintegral_congr_ae ?_
  filter_upwards [norm_positive_ae (0:Fin (n+1))] with v hv
  have h₁ : Measurable (fun s => (colDot (lineUnit v) s,perp (lineUnit v) s)) := by
    unfold perp colDot colSq
    fun_prop
  have h₂ : Measurable (Prod.mk (colSq v) : ℝ × ℝ → Mat) := measurable_const.prodMk measurable_id
  rw [← projection_joint _ (lineUnit_unit v hv),Measure.map_apply h₁ (h₂ hE)]
  rfl


theorem bart_coords (p : Columns k) : bart (coords p) = scatter p := by
  have he : √(colSq p.1) • lineUnit p.1 = p.1 := by
    by_cases h : p.1 = 0
    · simp [lineUnit,h]
    have hs : strength p.1 ≠ 0 := mt (strength_zero_iff _).mp h
    exact smul_inv_smul₀ hs _
  have hd : √(colSq p.1) * colDot (lineUnit p.1) p.2 = colDot p.1 p.2 := by
    have hu := congrArg (fun s => colDot s p.2) he
    simpa only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using hu
  simp [bart,coords,scatter,perp,hd]

/-- `sec:pluglik`. The scatter is the image of the three independent
coordinates. This holds even for one row. -/
theorem scatter_law (n : ℕ) :
    (columnsLaw (0 : Fin (n+1) → ℝ) 0).map scatter = (bartLaw (n+1)).map bart := by
  rw [← coords_law,Measure.map_map (by unfold bart; fun_prop) (coords_measurable _)]
  exact congrArg (fun f => Measure.map f (columnsLaw _ _)) (funext fun p => (bart_coords p).symm)

end CLRT.Plug
