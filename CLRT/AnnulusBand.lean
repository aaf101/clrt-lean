module
public import CLRT.AnnulusBoundary
public import CLRT.UpperStripBand
public import CLRT.AnnulusHullBundle
import all CLRT.SwapGaussianTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Lebesgue volume of the narrow strip around the boundary in F.4. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Upper Metric ProbabilityTheory
open scoped NNReal

def band (k : ℕ) (B : ℝ) : Set (Columns k) :=
  {p | strength p.2 ∈ Icc (5*B/4) (7*B/4)}

def disc (k : ℕ) (R : ℝ) : Set (Columns k) :=
  univ ×ˢ closedBall 0 R

def thin (n : ℕ) (α B w : ℝ) := band (n+2) B ∩ {p | |Upper.offset n α p| < w}

def unitVol (k : ℕ) := (volume : Measure (Fin k → ℝ)).real (ball 0 1)

theorem volume_ac (k : ℕ) : (volume : Measure (Fin k → ℝ)) ≪ gaussian 0 := by
  rw [gaussian,Swap.product_density _ (one_ne_zero : (1:ℝ≥0) ≠ 0)]
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable; unfold Swap.density gaussianPDFReal; fun_prop
  exact ae_of_all _ fun _ => (ENNReal.ofReal_pos.2 (Finset.prod_pos fun _ _ =>
    gaussianPDFReal_pos _ _ _ one_ne_zero)).ne'

theorem band_measurable (k : ℕ) (B : ℝ) : MeasurableSet (band k B) := by
  exact (by unfold strength colSq; fun_prop :
    Measurable (fun p : Columns k => strength p.2)) measurableSet_Icc

theorem band_subset (k : ℕ) (B : ℝ) : band k B ⊆ disc k (2*B) := by
  intro p hp
  exact ⟨mem_univ _,mem_closedBall_zero_iff.2 ((sup_norm_le_sqrt p.2).trans
    (by change strength p.2 ≤ _; linarith [hp.1,hp.2]))⟩

theorem disc_finite (k : ℕ) (R : ℝ) : reference k (disc k R) ≠ ⊤ := by
  rw [disc,reference,Measure.prod_prod,measure_univ,one_mul]
  exact (isCompact_closedBall _ _).measure_lt_top.ne

theorem disc_size (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (reference k).real (disc k R) = R^k * unitVol k := by
  rw [measureReal_def,disc,reference,Measure.prod_prod,measure_univ,one_mul,
    ←measureReal_def,Measure.addHaar_real_closedBall _ _ hR]
  simp [unitVol]

theorem strip_size (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (T : Fin (n+2) → ℝ) {w : ℝ}
    (hw : 0 < w) :
    (gaussian 0).real {S | |Upper.offset n α (S,T)| < w} ≤
      ((n+2:ℕ):ℝ) * (2*w / (zStar hα)^2) := by
  let c := knownCritical n α (colSq T)
  let H := fun S => c - Upper.offset n α (S,T)
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have hc : (zStar hα)^2 < c :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right (colSq T) 0) hz
      (zStar_cdf hα)).1
  have hm : Measurable H := measurable_const.sub
    ((offset_measurable n hα).comp (measurable_id.prodMk measurable_const))
  have hh := strip_mass (k := n+2) (by omega) (c := c+w)
    (by linarith : 0 < c+w) (by positivity : 0 < 2*w) hm (fun r S => offset_scale n α r S T)
  refine (measureReal_mono ?_).trans (hh.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) hz (by linarith)) (by positivity)))
  intro S hs
  obtain ⟨hl,hu⟩ := abs_lt.1 (show |Upper.offset n α (S,T)| < w from hs)
  change c+w-2*w < c-Upper.offset n α (S,T) ∧ c-Upper.offset n α (S,T) ≤ c+w
  constructor <;> linarith

theorem thin_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (B w : ℝ) :
    MeasurableSet (thin n α B w) :=
  (band_measurable _ _).inter (measurableSet_lt (offset_measurable n hα).norm measurable_const)

theorem band_finite (k : ℕ) (B : ℝ) : reference k (band k B) ≠ ⊤ :=
  ne_top_of_le_ne_top (disc_finite _ _) (measure_mono (band_subset k B))

theorem thin_finite (n : ℕ) (α B w : ℝ) : reference (n+2) (thin n α B w) ≠ ⊤ :=
  ne_top_of_le_ne_top (band_finite _ _) (measure_mono inter_subset_left)

/-- The two-sided strip in `sec:rapid` has measure at most a constant times
B^k w. Homogeneity gives this even without a restriction on d. -/
theorem thin_size (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {B w : ℝ} (hB : 0 ≤ B) (hw : 0 < w) :
    (reference (n+2)).real (thin n α B w) ≤
      ((n+2:ℕ):ℝ) * (2*w / (zStar hα)^2) * ((2*B)^(n+2) * unitVol (n+2)) := by
  let D := disc (n+2) (2*B)
  let M := ((n+2:ℕ):ℝ) * (2*w / (zStar hα)^2)
  have hm := thin_measurable n hα B w
  have hd : MeasurableSet D := MeasurableSet.univ.prod measurableSet_closedBall
  have hi : Integrable ((thin n α B w).indicator (1 : Columns (n+2) → ℝ)) (reference (n+2)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (thin_finite n α B w))
  have hj : Integrable (D.indicator (1 : Columns (n+2) → ℝ)) (reference (n+2)) :=
    (integrable_indicator_iff hd).mpr (integrableOn_const (disc_finite (n+2) (2*B)))
  rw [←disc_size (n+2) (by positivity : 0 ≤ 2*B),←integral_indicator_one hm,
    ←integral_indicator_one hd,reference,integral_prod_symm _ hi,integral_prod_symm _ hj,
    ← integral_const_mul]
  apply integral_mono hi.integral_prod_right (hj.integral_prod_right.const_mul M)
  intro T
  by_cases ht : T ∈ closedBall 0 (2*B)
  · have he (S : Fin (n+2) → ℝ) : (S,T) ∈ D := ⟨mem_univ _,ht⟩
    let E := {S | |Upper.offset n α (S,T)| < w}
    have hE : MeasurableSet E :=
      measurableSet_lt ((offset_measurable n hα).comp (measurable_id.prodMk
        measurable_const)).norm measurable_const
    simp only [indicator_of_mem (he _),Pi.one_apply,integral_const,probReal_univ,one_smul,mul_one]
    refine le_trans ?_ (strip_size n hα T hw)
    rw [←integral_indicator_one hE]
    apply integral_mono
    · exact Integrable.of_bound ((measurable_const.indicator hm).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun S => by simp only [indicator]; split <;> norm_num)
    · exact (integrable_const _).indicator hE
    intro S
    dsimp only
    by_cases hs : (S,T) ∈ thin n α B w
    · rw [indicator_of_mem hs,indicator_of_mem (show S ∈ E from hs.2)]; rfl
    rw [indicator_of_notMem hs]
    exact indicator_nonneg (fun _ _ => zero_le_one) S
  · have he (S : Fin (n+2) → ℝ) : (S,T) ∉ D := fun h => ht h.2
    have hh (S : Fin (n+2) → ℝ) : (S,T) ∉ thin n α B w :=
      fun h => he S (band_subset _ _ h.1)
    simp only [indicator_of_notMem (he _),indicator_of_notMem (hh _),integral_zero,mul_zero,le_refl]

end CLRT.Annulus
