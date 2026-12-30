module
public import CLRT.CalDerivativeDensity
public import CLRT.SwitchLaw
import all CLRT.SwitchLaw
public import CLRT.BoundaryBoxes
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.SignedDensity
open Conditional (gaussian)
open Oracle (perp lineUnit lineUnit_unit)
open CalDerivative (density density_pos density_meas)

/-- At fixed T with positive squared length q, the signed projection
has law N(0,q) and is independent of the orthogonal sum of squares. -/
theorem slice_law {n : ℕ} (T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    (gaussian 0).map (fun S => (colDot S T, colSq S - (colDot S T)^2/colSq T)) =
      (gaussianReal 0 (colSq T).toNNReal).prod (chiSqLaw (n+1)) := by
  have h : 0 < Real.sqrt (colSq T) := Real.sqrt_pos.2 hq
  have hv : NNReal.mk ((Real.sqrt (colSq T))^2) (sq_nonneg _) * 1 = (colSq T).toNNReal := by
    ext
    simp [Real.sq_sqrt hq.le, Real.toNNReal_of_nonneg hq.le]
  have hz : (gaussianReal 0 1).map (fun z => z * Real.sqrt (colSq T)) =
      gaussianReal 0 (colSq T).toNNReal := by
    rw [gaussianReal_map_mul_const, hv, mul_zero]
  have hm : Measurable (fun z => z * Real.sqrt (colSq T)) := by fun_prop
  have he : Measurable (fun s => (colDot (lineUnit T) s, perp (lineUnit T) s)) := by
    unfold perp colDot colSq
    fun_prop
  rw [← hz, ← Measure.map_id (μ:=chiSqLaw (n+1)), Measure.map_prod_map _ _ hm measurable_id,
    ← Switch.joint_null _ (lineUnit_unit T hq), Measure.map_map (hm.prodMap measurable_id) he]
  congr 1
  funext S
  have hd : colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Function.comp_apply,Prod.map_apply,id_eq,perp,hd,div_mul_cancel₀ _ h.ne',
    div_pow, Real.sq_sqrt hq.le]

/-- The residual distance d at s₀ = 0. The inverse chart sends
(q,z,s₀) to d = base q z + s₀. -/
def base (n : ℕ) (α q z : ℝ) : ℝ :=
  q + knownCritical n α q - z^2 / knownCritical n α q - z^2/q

def toCoords (n : ℕ) (α : ℝ) (p : Columns (n+2)) : ℝ × ℝ × ℝ :=
  let q := colSq p.2
  let z := colDot p.1 p.2
  (q,z,colSq p.1-z^2/q-base n α q z)

theorem x_formula (n : ℕ) (α : ℝ) (p : Columns (n+2)) :
    let r := toCoords n α p
    colSq p.1 = r.1 + knownCritical n α r.1 - r.2.1^2 / knownCritical n α r.1 + r.2.2 := by
  simp only [toCoords,base]
  ring

theorem offset_formula (n : ℕ) (α : ℝ) (p : Columns (n+2)) :
    offset n α (statistic p) = (toCoords n α p).2.2 := by
  simp only [statistic,offset,xx,toCoords,base,sq_abs]
  ring

theorem rule (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (p : Columns (n+2)) :
    (knownRule n hα).reject (statistic p) =
      if 0 < (toCoords n α p).2.2 then 1 else 0 := by
  rw [offset_rule,offset_formula]

def normal (q z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * q))⁻¹ * Real.exp (-(z^2)/(2*q))

theorem normal_nonneg (q z : ℝ) : 0 ≤ normal q z := by
  unfold normal
  positivity

def slice (n : ℕ) (α q : ℝ) (p : ℝ × ℝ) : ℝ :=
  normal q p.1 * density n (base n α q p.1 + p.2)

def pdf (n : ℕ) (α : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  density (n+1) p.1 * slice n α p.1 p.2

theorem pdf_pos (n : ℕ) (α : ℝ) (p : ℝ × ℝ × ℝ) (hq : 0 < p.1)
    (hd : 0 < base n α p.1 p.2.1 + p.2.2) : 0 < pdf n α p := by
  exact mul_pos (density_pos _ hq) (mul_pos (by unfold normal; positivity) (density_pos n hd))

theorem coords_meas (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (toCoords n α) := by
  have hm := (critical_continuous n hα).measurable
  unfold toCoords base colSq colDot
  fun_prop

theorem slice_meas (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (fun p : ℝ × ℝ × ℝ => slice n α p.1 p.2) := by
  have hm := (critical_continuous n hα).measurable
  have hd := density_meas n
  unfold slice base normal
  fun_prop

end CLRT.SignedDensity

