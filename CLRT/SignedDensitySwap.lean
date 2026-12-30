module
public import CLRT.SignedDensityBox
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


variable {n : ℕ} {α δ : ℝ} {E : Set Chart}


theorem reflect_meas : Measurable reflect := by unfold reflect; fun_prop

namespace Box

variable (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E)

theorem expectation (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E)
    {W : Data → ℝ} (hm : Measurable W) (hi : Integrable W (centralData (n+2))) :
    (∫ p, (h.transfer hα).reject p * W p ∂centralData (n+2)) =
      ∫ p, (h.raw hα).reject p * W (fold n α p) ∂(columnsLaw 0 0).map (toCoords n α) := by
  let P := (columnsLaw 0 0).map (toCoords n α)
  let F := fun p => (h.raw hα).reject p * W (fold n α p)
  have hW : Integrable (W ∘ fold n α) P := by
    apply (integrable_map_measure hm.aestronglyMeasurable
      (fold_meas n hα).aemeasurable).mp
    rw [show P.map (fold n α) = _ from central_fold n hα]
    exact hi
  have hF : Measurable F := (h.raw hα).measurable.mul (hm.comp (fold_meas n hα))
  have hF₁ : Integrable F P := (h.raw hα).mul_integrable hW
  have hF₂ : Integrable (F ∘ reflect) P := by
    apply (integrable_map_measure hF.aestronglyMeasurable reflect_meas.aemeasurable).mp
    rwa [show P.map reflect = P from reflect_law n hα]
  have he : (∫ p, F (reflect p) ∂P) = ∫ p, F p ∂P := by
    rw [← integral_map reflect_meas.aemeasurable hF.aestronglyMeasurable,
      show P.map reflect = P from reflect_law n hα]
  rw [← central_fold n hα, integral_map (fold_meas n hα).aemeasurable
    (show Measurable (fun p => (h.transfer hα).reject p * W p) from
      (h.transfer hα).measurable.mul hm).aestronglyMeasurable]
  calc
    _ = ∫ p, (F p + F (reflect p))/2 ∂P := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      dsimp only
      rw [h.transfer_fold hα]
      simp only [F,fold_reflect]
      ring
    _ = ∫ p, F p ∂P := by
      rw [integral_div, integral_add hF₁ (show Integrable (fun p => F (reflect p)) P from hF₂), he]
      ring

theorem uniform (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E)
    {W : Data → ℝ} (hm : Measurable W) (hi : Integrable W (centralData (n+2))) :
    (∫ p, (h.transfer hα).reject p * W p ∂centralData (n+2)) =
      δ * ∫ p in E, W (fold n α p) := by
  rw [h.expectation hα hm hi, joint n hα,
    integral_withDensity_eq_integral_toReal_smul (pdf_meas n hα).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_indicator h.measurable, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ E
  · have hf := h.pos.trans_le (h.bound _ hp)
    simp only [raw,indicator_of_mem hp, ENNReal.toReal_ofReal hf.le, smul_eq_mul]
    field_simp
  simp [raw,indicator_of_notMem hp]


/-- Each signed perturbation has q-marginal δ times the marginal
of Lebesgue measure on the box. -/
theorem marginal (hα : α ∈ Ioo (0:ℝ) 1) (h : Box n α δ E)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ p in coordQ ⁻¹' s, (h.transfer hα).reject p ∂centralData (n+2)) =
      δ * volume.real (E ∩ s ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hm : Measurable ((coordQ ⁻¹' s).indicator (1:Data → ℝ)) :=
    measurable_one.indicator (coordQ_measurable hs)
  have hi : Integrable ((coordQ ⁻¹' s).indicator (1:Data → ℝ)) (centralData (n+2)) :=
    (integrable_const 1).indicator (coordQ_measurable hs)
  have he := h.uniform hα hm hi
  have h₁ : (fun p => (h.transfer hα).reject p * (coordQ ⁻¹' s).indicator 1 p) =
      (coordQ ⁻¹' s).indicator (h.transfer hα).reject := by
    ext p
    by_cases hp : coordQ p ∈ s <;> simp [indicator,hp]
  have h₂ : (fun p => (coordQ ⁻¹' s).indicator (1:Data → ℝ) (fold n α p)) =
      (s ×ˢ (univ : Set (ℝ × ℝ))).indicator 1 := by
    ext p
    by_cases hp : p.1 ∈ s <;> simp [indicator,coordQ,fold,hp]
  rw [h₁,integral_indicator (coordQ_measurable hs),h₂,integral_indicator_one (hs.prod MeasurableSet.univ),
    measureReal_restrict_apply (hs.prod MeasurableSet.univ),inter_comm] at he
  exact he

end Box

variable {I : Set ℝ} {U V : Set (ℝ × ℝ)} {ξ V₀ : ℝ}

/-- Product boxes of equal positive finite volume with the same q interval.
The sets of signed (z,s₀) pairs need not themselves be rectangles. -/
structure Pair (n : ℕ) (α ξ δ V₀ : ℝ) (I : Set ℝ) (U V : Set (ℝ × ℝ)) : Prop where
  accept : Box n α δ (I ×ˢ U)
  reject : Box n α δ (I ×ˢ V)
  vol₁ : volume.real (I ×ˢ U) = V₀
  vol₂ : volume.real (I ×ˢ V) = V₀
  pos : 0 < V₀
  left : ∀ p ∈ I ×ˢ U, fold n α p ∉ agreement ξ ∧ p.2.2 ≤ 0
  right : ∀ p ∈ I ×ˢ V, fold n α p ∉ agreement ξ ∧ 0 < p.2.2

theorem Pair.equal_sections (h : Pair n α ξ δ V₀ I U V) :
    volume.real U = volume.real V := by
  have h₁ := h.vol₁
  have h₂ := h.vol₂
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),measureReal_prod_prod] at h₁ h₂
  have hp : volume.real I ≠ 0 :=
    left_ne_zero_of_mul (h₁.trans_ne h.pos.ne')
  exact mul_left_cancel₀ hp (h₁.trans h₂.symm)

def Pair.swap (hα : α ∈ Ioo (0:ℝ) 1) (h : Pair n α ξ δ V₀ I U V) :
    Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα) where
  add := h.accept.transfer hα
  remove := h.reject.transfer hα
  room p := by
    by_cases hp : (h.accept.transfer hα).reject p = 0
    · rw [hp]
      exact sub_nonneg.mpr ((knownRule n hα).bounds p).2
    obtain ⟨r,hr,rfl⟩ := h.accept.supported hα hp
    rw [offset_rule,fold_offset,ite_eq_right (not_lt.mpr (h.left r hr).2),sub_zero]
    exact ((h.accept.transfer hα).bounds _).2
  available p := by
    by_cases hp : (h.reject.transfer hα).reject p = 0
    · rw [hp]
      exact ((knownRule n hα).bounds p).1
    obtain ⟨r,hr,rfl⟩ := h.reject.supported hα hp
    rw [offset_rule,fold_offset,ite_eq_left (h.right r hr).2]
    exact ((h.reject.transfer hα).bounds _).2
  fixed p hp := by
    constructor
    · by_contra hn
      obtain ⟨r,hr,rfl⟩ := h.accept.supported hα hn
      exact (h.left r hr).1 hp
    by_contra hn
    obtain ⟨r,hr,rfl⟩ := h.reject.supported hα hn
    exact (h.right r hr).1 hp
  balance s hs := by
    rw [h.accept.marginal hα s hs,h.reject.marginal hα s hs,prod_inter_prod,prod_inter_prod,
      inter_univ,inter_univ,Measure.volume_eq_prod ℝ (ℝ × ℝ),measureReal_prod_prod,
      measureReal_prod_prod,h.equal_sections]

end CLRT.SignedDensity

