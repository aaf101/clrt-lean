module

public import CLRT.PlugSizeInfinity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Orientation invariance and a uniform tail bound in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

theorem rejection_rotate (m : ℕ) (p : Index) (v w : Fin (n+1) → ℝ) (he : colSq v = colSq w) :
    rejection n m p.2 v = rejection n m p.2 w := by
  obtain ⟨H,hH⟩ := rotate_exists _ _ he
  have h₀ : MeasurePreserving (rotate H) (gaussian 0) (gaussian 0) :=
    ⟨rotate_measurable _,rotate_gaussian _⟩
  have h₁ : MeasurePreserving (rotate H) (gaussian v) (gaussian w) :=
    ⟨rotate_measurable _,(rotate_shift _ _).trans (congrArg gaussian hH)⟩
  let f := Prod.map (Prod.map (rotate H) (rotate H)) (id : Columns m → Columns m)
  have hf : MeasurePreserving f (law m v) (law m w) :=
    (h₀.prod h₁).prod (MeasurePreserving.id _)
  change (∫ x, decision m p x ∂law m v) = ∫ x, decision m p x ∂law m w
  rw [← hf.map_eq,integral_map_of_stronglyMeasurable hf.measurable
    (decision_measurable _ _ _).stronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  have hr (a : ℝ) (S T : Fin (n+1) → ℝ) :
      rotate H (T - a • S) = rotate H T - a • rotate H S := by
    rw [sub_eq_add_neg,← neg_smul,rotate_add,rotate_smul,neg_smul,sub_eq_add_neg]
  refine (simultaneous_rotation (levelRule p.2 n) (plugin x).1 (plugin x).2
    (rotate H) (rotate_dot H)).symm.trans ?_
  simp only [decision,plugin,f,Prod.map,rotate_smul,hr,id_eq]

theorem first_tail (n m : ℕ) (v : Fin (n+1) → ℝ) (c : ℝ) :
    (∫ x, if c < colSq (plugin x).1 then (1:ℝ) else 0 ∂law m v) =
      Ftail (n+1) m (c/((n:ℝ)+1)) := by
  let A := {p : ℝ × ℝ | c/((n:ℝ)+1) < (p.1/((n:ℝ)+1))/(p.2/m)}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  let f := fun x : Columns (n+1) × Columns m => (colSq x.1.1,colSq x.2.1)
  have hp : MeasurePreserving f (law m v) ((chiSqLaw (n+1)).prod (chiSqLaw m)) :=
    (colSq_first _ v).prod (colSq_first _ 0)
  have he : (fun x => if c < colSq (plugin x).1 then (1:ℝ) else 0) =
      (f ⁻¹' A).indicator 1 := by
    ext x
    simp only [Set.indicator,f,Set.mem_preimage,A,Set.mem_ofPred_eq,Pi.one_apply,
      plugin,colSq_smul,inv_pow,firstSD_sq]
    apply if_congr _ rfl rfl
    rw [div_right_comm,div_lt_div_iff_of_pos_right (by positivity),
      div_eq_mul_inv (colSq x.1.1),mul_comm (colSq x.1.1)]
  rw [he,integral_indicator_one (hp.measurable ha),hp.measureReal_preimage ha.nullMeasurableSet]
  simp only [A,Ftail,Nat.cast_add,Nat.cast_one]

theorem rejection_bound (n m : ℕ) (p : Index) (v : Fin (n+1) → ℝ) :
    rejection n m p.2 v ≤ Ftail (n+1) m (star p/((n:ℝ)+1)) := by
  rw [← first_tail n m v]
  let A := {x : Columns (n+1) × Columns m | star p < colSq (plugin x).1}
  have hm : MeasurableSet A :=
    measurableSet_lt measurable_const ((show Measurable (colSq (ι:=Fin (n+1))) by
      unfold colSq;fun_prop).comp (measurable_fst.comp (plugin_measurable _ _)))
  have hi : Integrable (fun x => if star p < colSq (plugin x).1 then (1:ℝ) else 0)
      (law m v) := by
    refine Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun x => by split_ifs <;> simp
  refine integral_mono (decision_int m p v) hi (fun x => ?_)
  obtain ⟨S,T⟩ := plugin x
  rw [level_reject]
  have he : star p ≤ cutoff p.2 n (colSq T) := critical_below _ _ _
  have h := (lr_bounds S T).2.2
  split_ifs <;> norm_num
  linarith

theorem rejection_one (m : ℕ) (p : Index) (v : Fin 1 → ℝ) :
    rejection 0 m p.2 v = Ftail 1 m (star p) := by
  have he := first_tail 0 m v (star p)
  simp only [Nat.cast_zero,zero_add,div_one] at he
  rw [← he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  obtain ⟨S,T⟩ := plugin x
  rw [level_reject]
  simp [colSq,colDot,lr_one_instrument,cutoff,star]

end CLRT.PlugSize
