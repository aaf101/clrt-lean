module

public import CLRT.FavorDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

abbrev Frame (n : ℕ) := Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2)

def splitColumn (k : ℕ) : (Fin (k+1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0

theorem splitColumn_pres (k : ℕ) :
    MeasurePreserving (splitColumn k).symm
      ((gaussianReal 0 1).prod (gaussian 0)) (gaussian 0) := by
  apply MeasurePreserving.symm (splitColumn k)
  exact measurePreserving_piFinSuccAbove (α := fun _ : Fin (k+1) => ℝ)
    (fun _ => gaussianReal 0 1) 0

theorem splitColumn_neg (x : ℝ) (v : Fin k → ℝ) :
    (splitColumn k).symm (-x,-v) = -(splitColumn k).symm (x,v) := by
  apply (splitColumn k).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have h (u : Fin (k+1) → ℝ) : splitColumn k (-u) = -(splitColumn k u) := rfl
  rw [h,MeasurableEquiv.apply_symm_apply]
  rfl

theorem neg_pres (k : ℕ) :
    MeasurePreserving (fun v : Fin k → ℝ => -v) (gaussian 0) (gaussian 0) :=
  ⟨measurable_id.neg,rotate_gaussian (LinearIsometryEquiv.neg ℝ (E := Vec k))⟩

private def refl (p : ℝ × (Fin k → ℝ)) :=
  (p.1, if p.1 < 0 then -p.2 else p.2)

private theorem refl_pres (k : ℕ) :
    MeasurePreserving (refl (k := k)) ((gaussianReal 0 1).prod (gaussian 0))
      ((gaussianReal 0 1).prod (gaussian 0)) := by
  have hm : Measurable (refl (k := k)) :=
    measurable_fst.prodMk (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_snd.neg measurable_snd)
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA,Measure.prod_apply (hm hA),Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  by_cases hx : x < 0
  · have he : Prod.mk x ⁻¹' (refl ⁻¹' A) =
        (fun v => -v) ⁻¹' (Prod.mk x ⁻¹' A) := by
      ext v
      simp [refl,hx]
    rw [he]
    exact (neg_pres k).measure_preimage
      ((measurable_prodMk_left hA).nullMeasurableSet)
  · have he : Prod.mk x ⁻¹' (refl ⁻¹' A) = Prod.mk x ⁻¹' A := by
      ext v
      simp [refl,hx]
    rw [he]

def build (H : Frame n) (y : ℝ) (v : Fin (n+1) → ℝ) (d : ℝ) :=
  rotate H ((splitColumn (n+1)).symm (sqrt y,sqrt d • v))

private theorem orient (H : Frame n) {g : (Fin (n+2) → ℝ) → ℝ}
    (he : ∀ S, g (-S) = g S) (x : ℝ) (v : Fin (n+1) → ℝ) :
    g (rotate H ((splitColumn (n+1)).symm (refl (x,v)))) =
      g (rotate H ((splitColumn (n+1)).symm (sqrt (x^2),v))) := by
  simp only [refl,sqrt_sq_eq_abs]
  split_ifs with h
  · rw [abs_of_neg h,← he (rotate H ((splitColumn (n+1)).symm (-x,v)))]
    have hm (u : Fin (n+2) → ℝ) : rotate H (-u) = - rotate H u := by
      simp [rotate]
    rw [← hm, ← splitColumn_neg, neg_neg]
  · rw [abs_of_nonneg (le_of_not_gt h)]

/-- The integral of any even function of S in a fixed frame. The signed
projection is folded at zero, with the transverse vector reversed on the
negative half. This formula includes a one-dimensional transverse space. -/
theorem even_integral (H : Frame n) {g : (Fin (n+2) → ℝ) → ℝ}
    (hg : Measurable g) (hi : Integrable g (gaussian 0)) (he : ∀ S, g (-S) = g S) :
    let m := fun p : (Fin (n+1) → ℝ) × ℝ =>
      ∫ y, g (build H y p.1 p.2) ∂chiSqLaw 1
    Integrable m ((directions (n+1)).prod (chiSqLaw (n+1))) ∧
      (∫ S, g S ∂gaussian 0) =
        ∫ d, ∫ v, m (v,d) ∂directions (n+1) ∂chiSqLaw (n+1) := by
  intro m
  let μ := (directions (n+1)).prod (chiSqLaw (n+1))
  let ν := (gaussianReal 0 1).prod μ
  have hp : MeasurePreserving (Polar.compose (k := n+1)) μ (gaussian 0) :=
    ⟨Polar.compose_measurable,Polar.gaussian_law 0⟩
  have hH : MeasurePreserving (rotate H) (gaussian 0) (gaussian 0) :=
    ⟨rotate_measurable H,rotate_gaussian H⟩
  have ha := (hH.comp (splitColumn_pres (n+1))).comp
    ((refl_pres (n+1)).comp ((MeasurePreserving.id (gaussianReal 0 1)).prod hp))
  let F := fun p : ℝ × (Fin (n+1) → ℝ) × ℝ => g (build H (p.1^2) p.2.1 p.2.2)
  have hF : Integrable F ν := by
    have h := (ha.integrable_comp hi.aestronglyMeasurable).mpr hi
    exact h.congr (ae_of_all _ fun p => orient H he p.1 (Polar.compose p.2))
  have heq : (∫ S, g S ∂gaussian 0) = ∫ p, F p ∂ν := by
    have h := integral_map_of_stronglyMeasurable (μ := (gaussianReal 0 1).prod μ) ha.measurable hg.stronglyMeasurable
    rw [ha.map_eq] at h
    exact h.trans (integral_congr_ae (ae_of_all _ fun p => orient H he p.1 (Polar.compose p.2)))
  have hm (p : (Fin (n+1) → ℝ) × ℝ) :
      m p = ∫ x, F (x,p) ∂gaussianReal 0 1 := by
    have hs : Measurable (fun y => g (build H y p.1 p.2)) :=
      hg.comp ((rotate_measurable H).comp ((splitColumn (n+1)).symm.measurable.comp
        (measurable_id.sqrt.prodMk measurable_const)))
    unfold m
    rw [chiSqLaw_one,integral_map_of_stronglyMeasurable (by fun_prop) hs.stronglyMeasurable]
  have hi' : Integrable m μ :=
    hF.integral_prod_right.congr (ae_of_all _ fun p => (hm p).symm)
  refine ⟨hi',?_⟩
  rw [heq,integral_prod_symm _ hF,← integral_prod_symm m hi']
  exact integral_congr_ae (ae_of_all _ fun p => (hm p).symm)

end CLRT.Favor

