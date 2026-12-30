module

public import CLRT.FavorTurn
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Differentiation of integrals over rotating coordinates in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real WithLp

variable {n : ℕ} {i : Fin (n+2)} {v u : Fin (n+2) → ℝ}


def unitSet (k : ℕ) := {v : Fin k → ℝ | colSq v = 1}

theorem coordinate_mem {k : ℕ} {w : Fin k → ℝ} (hw : colSq w = 1) (i : Fin k) :
    w i ∈ Icc (-1:ℝ) 1 := by
  have h : w i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => (w j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hw
  exact ⟨by nlinarith,by nlinarith⟩

theorem unit_compact (k : ℕ) : IsCompact (unitSet k) := by
  apply (isCompact_Icc (a := fun _ : Fin k => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
  · exact isClosed_eq (by unfold colSq; fun_prop) continuous_const
  · intro w hw
    exact ⟨fun j => (coordinate_mem hw j).1,fun j => (coordinate_mem hw j).2⟩

theorem int_unit {k : ℕ} {f : (Fin k → ℝ) → ℝ} (j : Fin k)
    (hf : ContinuousOn f (unitSet k)) : Integrable f (directions k) := by
  have he := hf.integrableOn_compact (μ := directions k) (unit_compact k)
  have ht : ∀ᵐ v ∂directions k, v ∈ unitSet k := directions_unit j
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ht] at he

/-- `sec:angular`. An infinitesimal rotation integrates to zero. Only
continuity on the sphere is required for the integrand and its derivative. -/
theorem orbit_derivative (hi : i ≠ 0) {F G : (Fin (n+2) → ℝ) → ℝ}
    (hf : ContinuousOn F (unitSet (n+2))) (hg : ContinuousOn G (unitSet (n+2)))
    (h : ∀ v : Fin (n+2) → ℝ, colSq v = 1 → ∀ t,
      HasDerivAt (fun x => F (turn i x v)) (G (turn i t v)) t) :
    ∫ v, G v ∂directions (n+2) = 0 := by
  have hr (t : ℝ) : MapsTo (turn i t) (unitSet (n+2)) (unitSet (n+2)) :=
    fun v hv => (turn_sq hi t v).trans hv
  have hm (t) := (turn_continuous i t).measurable
  have he (t) : (∫ v, F (turn i t v) ∂directions (n+2)) = ∫ v, F v ∂directions (n+2) := by
    have hu := (int_unit i hf).aestronglyMeasurable
    rw [← turn_law hi t] at hu
    rw [← integral_map (hm t).aemeasurable hu,turn_law hi t]
  obtain ⟨M,hM⟩ := (unit_compact _).exists_bound_of_continuousOn hg
  have hf' (t) := int_unit i (hf.comp (turn_continuous i t).continuousOn (hr t))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v => F (turn i t v)) (F' := fun t v => G (turn i t v))
    (x₀ := 0) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hf' t).aestronglyMeasurable) (hf' 0)
    (by simpa only [turn_start] using (int_unit i hg).aestronglyMeasurable)
    ((directions_unit i).mono fun v hv t _ => hM _ (hr t hv))
    (integrable_const M)
    ((directions_unit i).mono fun v hv t _ => h v hv t)).2
  simp only [he,turn_start] at hd
  exact hd.unique (hasDerivAt_const _ _)

end CLRT.Favor
