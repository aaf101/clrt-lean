module

public import CLRT.LaplaceRegular
public import CLRT.AnalyticAverage
import Mathlib.Tactic.FunProp

/-!
# Integrating a family with a fixed integrable weight

The parameter-dependent beta averages and convolutions in `lem:cal`
can be used on the whole of an open parameter set. A compact
neighborhood supplies the local envelope.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
namespace CLRT.Laplace

variable {U V : Set ℂ} {a : ℝ → ℂ}

/-- An integrable weight times a continuous factor, uniformly for
parameters on compact subsets of the given open set. -/
theorem weighted_continuous {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : Set E} (ho : IsOpen D) {f : E → ℝ → ℂ}
    (ha : IntegrableOn a (Ioo (0:ℝ) 1))
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun z => ∫ t in Ioo (0:ℝ) 1, a t * f z t) D := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono hs (Subset.rfl)))
  apply ContinuousAt.continuousWithinAt
  refine ContinuousOn.continuousAt (continuousOn_of_dominated
    (bound := fun t => ‖a t‖ * B) ?_ ?_ (ha.norm.mul_const B) ?_) (closedBall_mem_nhds x hr)
  · intro z hz
    refine ha.aestronglyMeasurable.mul ?_
    exact (hc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hs hz,Ioo_subset_Icc_self ht⟩)).aestronglyMeasurable measurableSet_Ioo
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (z,t) ⟨hz,Ioo_subset_Icc_self ht⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact continuousOn_const.mul (hc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hz => ⟨hs hz,Ioo_subset_Icc_self ht⟩))

theorem weighted_analytic (ho : IsOpen U) {f : ℂ → ℝ → ℂ}
    (ha : IntegrableOn a (Ioo (0:ℝ) 1))
    (hc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => f z t) U) :
    AnalyticOnNhd ℂ (fun z => ∫ t in Ioo (0:ℝ) 1, a t * f z t) U := by
  classical
  let I := Ioo (0:ℝ) 1
  let G := fun z : ℂ => fun t : ℝ => if z ∈ U ∧ t ∈ I then a t * f z t else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict I) := by
    by_cases hz : z ∈ U
    · have hi : ContinuousOn (f z) I := hc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht => ⟨hz,Ioo_subset_Icc_self ht⟩)
      refine (ha.aestronglyMeasurable.mul (hi.aestronglyMeasurable measurableSet_Ioo)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (ite_eq_left ⟨hz,ht⟩).symm
    · simp only [G,hz,false_and,↓reduceIte]
      exact aestronglyMeasurable_const
  have hg (t : ℝ) : DifferentiableOn ℂ (fun z => G z t) U := by
    by_cases ht : t ∈ I
    · exact ((differentiableOn_const (a t)).mul
        (hd t (Ioo_subset_Icc_self ht)).differentiableOn).congr
        (fun _ hz => ite_eq_left ⟨hz,ht⟩)
    · exact (differentiableOn_const _).congr (fun _ _ => ite_eq_right (fun h => ht h.2))
  have h : AnalyticOnNhd ℂ (fun z => ∫ t in I, G z t) U := by
    refine analytic_integral_on ho hm hg ?_
    intro z hz
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn
      (hc.mono (Set.prod_mono hs (Subset.rfl)))
    refine ⟨_,ha.norm.mul_const B,_,closedBall_mem_nhds z hr,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro w hw
    rw [show G w t = _ from ite_eq_left (show w ∈ U ∧ t ∈ I from ⟨hs hw,ht⟩),norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (w,t) ⟨hw,Ioo_subset_Icc_self ht⟩) (norm_nonneg _)
  exact h.congr ho (fun _ hz => setIntegral_congr_fun measurableSet_Ioo
    (fun _ ht => ite_eq_left ⟨hz,ht⟩))


/-- A fixed weight suffices for the two parameter averages in `lem:cal`. -/
theorem regular_average {f : ℂ → ℂ → ℝ → ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (ha : IntegrableOn a (Ioo (0:ℝ) 1))
    (hc : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => f p.1.1 p.1.2 p.2)
      ((U ×ˢ V) ×ˢ Icc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, Regular U V (fun x y => f x y t)) :
    Regular U V (fun x y => ∫ t in Ioo (0:ℝ) 1, a t * f x y t) := by
  refine ⟨hu,hv,weighted_continuous (f := fun p t => f p.1 p.2 t) (hu.prod hv) ha hc,?_,?_⟩
  · intro y hy
    refine weighted_analytic (f := fun x t => f x y t) hu ha ?_ (fun t ht => (hf t ht).left y hy)
    exact hc.comp (f := fun p : ℂ × ℝ => ((p.1,y),p.2)) (by fun_prop)
      (fun _ hp => ⟨⟨hp.1,hy⟩,hp.2⟩)
  · intro x hx
    refine weighted_analytic (f := f x) hv ha ?_ (fun t ht => (hf t ht).right x hx)
    exact hc.comp (f := fun p : ℂ × ℝ => ((x,p.1),p.2)) (by fun_prop)
      (fun _ hp => ⟨⟨hx,hp.1⟩,hp.2⟩)

end CLRT.Laplace
