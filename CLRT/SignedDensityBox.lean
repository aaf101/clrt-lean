module
public import CLRT.SignedDensity
import all CLRT.Mixture
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed-coordinate box transfers and uniform averages in eq:swap. -/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.SignedDensity
open Conditional (gaussian)
open CalDerivative (density density_pos density_meas)

abbrev Chart := ℝ × ℝ × ℝ

variable {n : ℕ} {α δ : ℝ} {E : Set Chart}

def reflect (p : Chart) : Chart := (p.1,-p.2.1,p.2.2)

def fold (n : ℕ) (α : ℝ) (p : Chart) : Data :=
  ((p.1,|p.2.1|),base n α p.1 p.2.1 + p.2.2)

def expand (n : ℕ) (α : ℝ) (p : Data) : Chart := (p.1.1,p.1.2,offset n α p)

theorem fold_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Measurable (fold n α) := by
  have hm := (critical_continuous n hα).measurable
  unfold fold base
  fun_prop

theorem fold_reflect (n : ℕ) (α : ℝ) (p : Chart) :
    fold n α (reflect p) = fold n α p := by simp [fold,reflect,base]

theorem fold_offset (n : ℕ) (α : ℝ) (p : Chart) : offset n α (fold n α p) = p.2.2 := by
  simp only [offset,fold,xx,base,sq_abs]
  ring

theorem fold_coords (n : ℕ) (α : ℝ) :
    fold n α ∘ toCoords n α = statistic := by
  funext p
  simp [fold,toCoords,statistic]

theorem central_fold (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ((columnsLaw 0 0).map (toCoords n α)).map (fold n α) = centralData (n+2) := by
  rw [Measure.map_map (fold_meas n hα) (coords_meas n hα),fold_coords]
  rfl

theorem reflect_law (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ((columnsLaw 0 0).map (toCoords n α)).map reflect =
    (columnsLaw 0 0).map (toCoords n α) := by
  let g := gaussian (0 : Fin (n+2) → ℝ)
  have hh : MeasurePreserving Neg.neg g g :=
    ⟨measurable_neg, by simpa using neg_gaussian (0:Fin (n+2) → ℝ)⟩
  have hl := hh.prod (MeasurePreserving.id g)
  have he : reflect ∘ toCoords n α = toCoords n α ∘ Prod.map Neg.neg id := by
    funext p
    simp [reflect,toCoords,colDot,colSq,base,Finset.sum_neg_distrib]
  rw [Measure.map_map (by unfold reflect; fun_prop) (coords_meas n hα),he,
      ← Measure.map_map (coords_meas n hα) hl.measurable]
  exact congrArg (Measure.map (toCoords n α)) hl.map_eq

theorem pdf_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Measurable (pdf n α) :=
  ((density_meas (n+1)).comp measurable_fst).mul (slice_meas n hα)

structure Box (n : ℕ) (α δ : ℝ) (E : Set Chart) : Prop where
  measurable : MeasurableSet E
  pos : 0 < δ
  bound : ∀ p ∈ E, δ ≤ pdf n α p

namespace Box

variable (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E)

def raw (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E) : Test Chart where
  reject := E.indicator (fun p => δ / pdf n α p)
  measurable := (measurable_const.div (pdf_meas n hα)).indicator h.measurable
  bounds p := by
    by_cases hp : p ∈ E
    · have hf := h.pos.trans_le (h.bound p hp)
      rw [indicator_of_mem hp]
      exact ⟨div_nonneg h.pos.le hf.le, (div_le_one hf).mpr (h.bound p hp)⟩
    rw [indicator_of_notMem hp]
    exact ⟨le_rfl,zero_le_one⟩

def transfer (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E) : Test Data where
  reject p := if 0 ≤ p.1.2 then
      ((h.raw hα).reject (expand n α p) + (h.raw hα).reject (reflect (expand n α p)))/2
    else 0
  measurable := by
    have hh := (h.raw hα).measurable
    have hm := (critical_continuous n hα).measurable
    refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) ?_ measurable_const
    unfold reflect expand offset xx
    fun_prop
  bounds p := by
    split
    · have h₁ := (h.raw hα).bounds (expand n α p)
      have h₂ := (h.raw hα).bounds (reflect (expand n α p))
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
    exact ⟨le_rfl,zero_le_one⟩

theorem transfer_fold (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E) (p : Chart) :
    (h.transfer hα).reject (fold n α p) =
      ((h.raw hα).reject p + (h.raw hα).reject (reflect p))/2 := by
  have he : expand n α (fold n α p) = (p.1,|p.2.1|,p.2.2) := by
    rw [expand,fold_offset]
    rfl
  rw [transfer]
  simp only [he, show 0 ≤ (fold n α p).1.2 from abs_nonneg _,ite_true]
  rcases le_total 0 p.2.1 with hp|hp
  · rw [abs_of_nonneg hp]
  rw [abs_of_nonpos hp]
  simp only [reflect,neg_neg,Prod.mk.eta]
  rw [add_comm]

theorem supported (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E) {p : Data}
    (hp : (h.transfer hα).reject p ≠ 0) : ∃ r ∈ E, fold n α r = p := by
  by_cases hz : 0 ≤ p.1.2
  · have hf : fold n α (expand n α p) = p := by
      simp only [fold,expand,base,offset,xx,abs_of_nonneg hz]
      congr 1
      ring
    by_cases h₁ : expand n α p ∈ E
    · exact ⟨_,h₁,hf⟩
    by_cases h₂ : reflect (expand n α p) ∈ E
    · exact ⟨_,h₂,(fold_reflect _ _ _).trans hf⟩
    simp [transfer,raw,hz,h₁,h₂] at hp
  simp [transfer,hz] at hp

end Box

end CLRT.SignedDensity

