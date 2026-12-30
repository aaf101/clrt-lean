module

public import CLRT.PlugSizeFinite
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common-noise representation and joint continuity in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

def adjust (v : Fin k → ℝ) (p : Columns k × Columns m) :=
  ((p.1.1,v + p.1.2),p.2)

theorem adjust_law (m : ℕ) (v : Fin k → ℝ) :
    MeasurePreserving (adjust (m:=m) v) (law m 0) (law m v) :=
  ((MeasurePreserving.id _).prod
    (show MeasurePreserving (fun T => v+T) (gaussian 0) (gaussian v) from
      ⟨by fun_prop,shifted_gaussian v⟩)).prod (MeasurePreserving.id _)

theorem rejection_adjust (m : ℕ) (p : Index) (v : Fin (n+1) → ℝ) :
    rejection n m p.2 v = ∫ x, decision m p (adjust v x) ∂law m 0 := by
  change (∫ x, decision m p x ∂law m v) = _
  rw [← (adjust_law m v).map_eq,integral_map_of_stronglyMeasurable
    (adjust_law m v).measurable (decision_measurable n m p).stronglyMeasurable]

variable {ι : Type*} {l : Filter ι} {p : ι → Index} {r : Index}
    {v : ι → Fin (n+1) → ℝ} {u : Fin (n+1) → ℝ}

theorem rejection_dct [l.IsCountablyGenerated] (m : ℕ)
    {g : Columns (n+1) × Columns m → ℝ}
    (h : ∀ᵐ x ∂law m 0, Tendsto (fun i => decision m (p i) (adjust (v i) x))
      l (𝓝 (g x))) :
    Tendsto (fun i => rejection n m (p i).2 (v i)) l (𝓝 (∫ x, g x ∂law m 0)) := by
  simp_rw [rejection_adjust m (p _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall (fun i =>
      ((decision_measurable n m (p i)).comp (adjust_law m (v i)).measurable).aestronglyMeasurable))
    (Eventually.of_forall (fun i => ae_of_all _ (fun x => ?_))) (integrable_const _) h
  rw [norm_of_nonneg (decision_mem _ _).1]
  exact (decision_mem _ _).2

theorem indicator_limit {f g : ι → ℝ} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (hxy : x ≠ y) : Tendsto (fun i => if f i < g i then (1:ℝ) else 0) l
      (𝓝 (if x < y then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hxy.lt_or_gt with h|h
  · filter_upwards [hf.eventually_lt hg h] with i hi
    rw [ite_eq_left h,ite_eq_left hi]
  · filter_upwards [hg.eventually_lt hf h] with i hi
    rw [ite_eq_right h.not_gt,ite_eq_right hi.not_gt]

theorem finite_limit [l.IsCountablyGenerated] (m : ℕ) (hp : Tendsto p l (𝓝 r))
    (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun i => rejection n (m+2) (p i).2 (v i)) l (𝓝 (rejection n (m+2) r.2 u)) := by
  rw [rejection_adjust _ r u]
  apply rejection_dct
  filter_upwards [(adjust_law _ u).quasiMeasurePreserving.ae (boundary_null m r u)] with x hx
  have hc : Continuous (fun w => plugin (adjust w x)) := by
    simp only [plugin,adjust]
    fun_prop
  have he := det_tendsto hp ((hc.tendsto u).comp hv)
  simp only [decision,reject_det]
  exact indicator_limit tendsto_const_nhds he hx.symm

end CLRT.PlugSize
