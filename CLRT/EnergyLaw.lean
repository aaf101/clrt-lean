module
public import CLRT.EnergyChord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Distribution of the intermediate directions (`eq:fisher`). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Energy
open Conditional (gaussian)
open Window NormedSpace
variable {k n : ℕ} {f : (Fin k → ℝ) → ℝ} {A : ℝ≥0}
  {α a b s : ℝ} {u v : Fin k → ℝ}

open RotationAverage (Orthogonal act uniform joint_measurable)
open Oracle

def turn (H : Orthogonal k) := RotationAverage.joint H

def inside (s : ℝ) (p : Columns k) := point p.1 (mirror p.2 p.1) s

def radius (b : ℝ) (p : Columns k) := colSq (p.2 - b • p.1)

theorem inside_meas (k : ℕ) :
    Measurable (fun p : Columns k × ℝ => inside p.2 p.1) := by
  have hm : Measurable (fun p : Columns k => (p.1,mirror p.2 p.1)) :=
    by unfold mirror lineUnit colSq colDot; fun_prop
  have hq : Measurable (fun p : Columns k × ℝ => ((p.1.1,mirror p.1.2 p.1.1),p.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def,inside] using (point_meas k).comp hq

private theorem turn_law (H : Orthogonal k) (b : ℝ) :
    MeasurePreserving (turn H) (joint k b) (joint k b) := by
  have hm : Measurable (act H) := rotate_measurable _
  have he : MeasurePreserving (act H) (directions k) (directions k) := ⟨hm,directions_rotate _⟩
  have hg : MeasurePreserving (act H) (gaussian 0) (gaussian 0) := ⟨hm,rotate_gaussian _⟩
  have ht : MeasurePreserving (turn H) ((directions k).prod (gaussian 0))
      ((directions k).prod (gaussian 0)) := he.prod hg
  refine ⟨ht.measurable,?_⟩
  have heq : turn H ∘ move b = move b ∘ turn H := by
    funext p
    refine Prod.ext rfl ?_
    change act H (b • p.1+p.2) = b • act H p.1 + act H p.2
    unfold act
    rw [rotate_add,rotate_smul]
  rw [joint,Measure.map_map ht.measurable (move_meas _ _),heq,
    ← Measure.map_map (move_meas _ _) ht.measurable,ht.map_eq]

private theorem commutes (H : Orthogonal k) (b s : ℝ) (p : Columns k) :
    radius b (turn H p) = radius b p ∧ inside s (turn H p) = act H (inside s p) := by
  let L := Unitary.linearIsometryEquiv H
  have sub (x y : Fin k → ℝ) : rotate L (x-y) = rotate L x - rotate L y := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ y,rotate_add,rotate_smul,neg_one_smul,sub_eq_add_neg]
  have sq (x : Fin k → ℝ) : colSq (rotate L x) = colSq x := by
    simpa [colSq,colDot,sq] using rotate_dot L x x
  have dir (x : Fin k → ℝ) : direction (rotate L x) = rotate L (direction x) := by
    rw [direction,sq,← rotate_smul]; rfl
  have mir : mirror (rotate L p.2) (rotate L p.1) = rotate L (mirror p.2 p.1) := by
    unfold mirror
    change _ • direction (rotate L p.2) - _ = _
    simp only [show lineUnit = direction (k:=k) from rfl,dir,rotate_dot,sub,rotate_smul]
  have seg (x y : Fin k → ℝ) :
      segment (rotate L x) (rotate L y) s = rotate L (segment x y s) := by
    rw [segment,segment,rotate_add,rotate_smul,sub]
  change colSq (rotate L p.2 - b • rotate L p.1) = _ ∧
    point (rotate L p.1) (mirror (rotate L p.2) (rotate L p.1)) s = rotate L (inside s p)
  rw [← rotate_smul,← sub,sq,mir]
  refine ⟨rfl,?_⟩
  simp only [inside,point,seg,sq,dir]
  split <;> rfl

private theorem invariant (b : ℝ) (τ : Test (Columns k)) :
    (∫ p, ∫ H, τ.reject (turn H p) ∂uniform k ∂joint k b) = ∫ p, τ.reject p ∂joint k b := by
  let G : Test (Columns k × Orthogonal k) :=
    ⟨fun p => τ.reject (turn p.2 p.1),τ.measurable.comp joint_measurable,fun _ => τ.bounds _⟩
  rw [integral_integral_swap (G.integrable ((joint k b).prod (uniform k)))]
  have he (H : Orthogonal k) : (∫ p, τ.reject (turn H p) ∂joint k b) =
      ∫ p, τ.reject p ∂joint k b := by
    rw [← integral_map_of_stronglyMeasurable (turn_law H b).measurable τ.measurable.stronglyMeasurable,
      (turn_law H b).map_eq]
  simp only [he,integral_const,probReal_univ,one_smul]

def law (k : ℕ) (b : ℝ) := (joint k b).map (radius b (k:=k))

theorem radius_meas (k : ℕ) (b : ℝ) : Measurable (radius (k:=k) b) := by
  unfold radius colSq; fun_prop

instance (k : ℕ) (b : ℝ) : IsProbabilityMeasure (law k b) :=
  (Measure.isProbabilityMeasure_map_iff (radius_meas k b).aemeasurable).mpr inferInstance

theorem inside_fixed (k : ℕ) (s : ℝ) : Measurable (inside (k:=k) s) :=
  by simpa only [Function.comp_def, id_eq] using
    (inside_meas k).comp ((measurable_id (α := Columns k)).prodMk (measurable_const (a:=s)))

/-- A rotating chord point is uniform at each fraction of its length, even
after conditioning on the squared noise radius. -/
theorem independent (j : Fin k) (b s : ℝ) :
    MeasurePreserving (fun p : Columns k => (radius b p,inside s p)) (joint k b)
      ((law k b).prod (directions k)) := by
  have hm := (radius_meas k b).prodMk (inside_fixed k s)
  have : IsProbabilityMeasure ((joint k b).map (fun p => (radius b p,inside s p))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,Measure.ext_prod ?_⟩
  intro D E hD hE
  let W := {p : Columns k | radius b p ∈ D ∧ inside s p ∈ E}
  have hw : MeasurableSet W := hm (hD.prod hE)
  let τ : Test (Columns k) := ⟨W.indicator (fun _ => 1),measurable_const.indicator hw,
    fun p => by by_cases h : p ∈ W <;> simp [h]⟩
  let g : Test (Fin k → ℝ) := ⟨E.indicator (fun _ => 1),measurable_const.indicator hE,
    fun p => by by_cases h : p ∈ E <;> simp [h]⟩
  have he : ∀ᵐ p ∂joint k b, (∫ H, τ.reject (turn H p) ∂uniform k) =
      D.indicator (fun _ => (directions k).real E) (radius b p) := by
    filter_upwards [joint_unit j b] with p hp
    have hu := Polar.haar_unit g j _ (point_unit hp (mirror p.2 p.1) s)
    have hh (H : Orthogonal k) : inside s (turn H p) = act H (inside s p) :=
      (commutes H b s p).2
    have hr (H : Orthogonal k) : radius b (turn H p) = radius b p :=
      (commutes H b s p).1
    by_cases h : radius b p ∈ D
    · change (∫ H, g.reject (act H (inside s p)) ∂uniform k) = _ at hu
      rw [indicator_of_mem h]
      have ht (H : Orthogonal k) : τ.reject (turn H p) = g.reject (act H (inside s p)) := by
        by_cases hh' : act H (inside s p) ∈ E
        · have hhH : turn H p ∈ W := ⟨(hr H).symm ▸ h,by rw [hh]; exact hh'⟩
          simp [τ,g,hhH,hh']
        · have hn : turn H p ∉ W := fun hm => hh' ((hh H) ▸ hm.2)
          simp [τ,g,hn,hh']
      simp only [ht]
      rw [hu]
      simp [g,integral_indicator hE]
    · simp [τ,W,indicator,hr,h]
  have H := (integral_congr_ae he).symm.trans (invariant b τ)
  rw [← integral_map_of_stronglyMeasurable (radius_meas k b) (measurable_const.indicator hD).stronglyMeasurable,
    integral_indicator hD,setIntegral_const,smul_eq_mul] at H
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  rw [Measure.map_apply hm (hD.prod hE), Measure.prod_prod,ENNReal.toReal_mul]
  change ((joint k b) W).toReal = _
  simpa only [τ,integral_indicator hw,setIntegral_const,smul_eq_mul,mul_one,law,measureReal_def]
    using H.symm

end CLRT.Fisher.Energy
