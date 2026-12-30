module

public import CLRT.PlugSizeF
public import CLRT.Small
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nondegeneracy and the residual denominator in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

open ProbabilityTheory

theorem resid_sq (r : Columns m) (hr : 0 < colSq r.1) :
    colSq (resid r) = projectionResidual r := by
  have he : resid r = fitColumn r.1 r.2 (-coef r) 1 := by
    ext i
    simp [resid,fitColumn,sub_eq_add_neg,add_comm]
  have hd : colDot r.2 r.1 = colDot r.1 r.2 := by simp [colDot,mul_comm]
  rw [he,fitColumn_sq,projectionResidual,statistic]
  simp only [hd,coef]
  field_simp
  ring

theorem colSq_first (m : ℕ) (v : Fin m → ℝ) :
    MeasurePreserving (fun r : Columns m => colSq r.1) (columnsLaw 0 v) (chiSqLaw m) := by
  have h : MeasurePreserving (colSq (ι:=Fin m)) (gaussian 0) (chiSqLaw m) :=
    ⟨by unfold colSq;fun_prop,rfl⟩
  exact h.comp measurePreserving_fst

theorem residual_positive (m : ℕ) :
    ∀ᵐ r ∂(columnsLaw (0:Fin (m+2) → ℝ) 0), 0 < firstSD r ∧ 0 < secondSD r := by
  have h : ∀ᵐ r ∂(columnsLaw (0:Fin (m+2) → ℝ) 0), 0 < colSq r.1 :=
    ae_of_ae_map (colSq_first _ 0).measurable.aemeasurable
      (by rw [(colSq_first _ 0).map_eq];exact chi_pos _)
  have hm : Measurable (projectionResidual (k:=m+2)) :=
    measurable_snd.comp (statistic_measurable.comp measurable_swap)
  have h' : ∀ᵐ r ∂(columnsLaw (0:Fin (m+2) → ℝ) 0), 0 < projectionResidual r :=
    ae_of_ae_map hm.aemeasurable (by rw [projectionResidual_law];exact chi_pos _)
  filter_upwards [h,h'] with r hr hr'
  rw [firstSD,secondSD,resid_sq r hr]
  constructor <;> positivity

theorem firstSD_sq (r : Columns m) : firstSD r ^ 2 = colSq r.1/m :=
  sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem projection_pair (m : ℕ) (u v : Fin k → ℝ) (hu : colSq u = 1) :
    MeasurePreserving (fun p : Columns k × Columns m => ((colDot u p.1.1)^2,colSq p.2.1))
      ((columnsLaw 0 v).prod (columnsLaw 0 0)) ((chiSqLaw 1).prod (chiSqLaw m)) := by
  have hp : MeasurePreserving (colDot u) (gaussian 0) (gaussianReal 0 1) :=
    ⟨by unfold colDot;fun_prop,by simpa [colDot] using Oracle.projection_law u hu 0⟩
  have hs : MeasurePreserving (fun s : ℝ => s^2) (gaussianReal 0 1) (chiSqLaw 1) :=
    ⟨measurable_id.pow_const _,chiSqLaw_one.symm⟩
  exact ((hs.comp hp).comp measurePreserving_fst).prod (colSq_first m 0)

end CLRT.PlugSize
