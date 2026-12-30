module
public import CLRT.SignedDensitySlice
import all CLRT.CalDerivativeDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.SignedDensity
open Conditional (gaussian)
open Oracle (perp lineUnit lineUnit_unit)
open CalDerivative (density density_pos density_meas)


private theorem inner (n : ℕ) (α q z : ℝ) (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (normal q z) *
      (∫⁻ y, f (q,z,y-base n α q z) ∂chiSqLaw (n+1)) =
    ∫⁻ y, ENNReal.ofReal (slice n α q (z,y)) * f (q,z,y) := by
  have hg : Measurable (gammaPDF (((n:ℝ)+1)/2) (1/2)) := (density_meas n).ennreal_ofReal
  have hm : Measurable (fun y => f (q,z,y-base n α q z)) := by fun_prop
  rw [Laplace.chi_gamma, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hg hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left_eq_self _ (base n α q z)]
  apply lintegral_congr
  intro r
  simp only [Pi.mul_apply,add_sub_cancel_left,slice,gammaPDF,density,
    ENNReal.ofReal_mul (normal_nonneg _ _),mul_assoc]

private theorem slice_pair (n : ℕ) {α q : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r : ℝ × ℝ, f (q,r.1,r.2-base n α q r.1) ∂(gaussianReal 0 q.toNNReal).prod (chiSqLaw (n+1))) =
     ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (slice n α q r) * f (q,r) := by
  let F := fun r : ℝ × ℝ => f (q,r.1,r.2-base n α q r.1)
  have hF : Measurable F := by
    unfold F base
    fun_prop
  have hG : Measurable (fun r : ℝ × ℝ => ENNReal.ofReal (slice n α q r) * f (q,r)) :=
    ((slice_meas n hα).ennreal_ofReal.mul hf).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ (show AEMeasurable (fun r : ℝ × ℝ => f (q,r.1,r.2-base n α q r.1)) _ from hF.aemeasurable)]
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hG.aemeasurable]
  rw [gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hq).ne']
  have hFm : Measurable (fun x => ∫⁻ y, f (q,x,y-base n α q x) ∂chiSqLaw (n+1)) := hF.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hFm]
  apply lintegral_congr
  intro z
  have he : gaussianPDF 0 q.toNNReal z = ENNReal.ofReal (normal q z) := by
    simp [gaussianPDF,gaussianPDFReal,normal,Real.toNNReal_of_nonneg hq.le]
  simp only [Pi.mul_apply,he]
  exact inner n α q z f hf

theorem slice_integral {n : ℕ} {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (T : Fin (n+2) → ℝ) (hq : 0 < colSq T)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ S, f (toCoords n α (S,T)) ∂gaussian 0) =
     ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (slice n α (colSq T) r) * f (colSq T,r) := by
  let q := colSq T
  let F := fun r : ℝ × ℝ => f (q,r.1,r.2-base n α q r.1)
  have hF : Measurable F := by
    unfold F base
    fun_prop
  have hZ : Measurable (fun S => (colDot S T, colSq S - (colDot S T)^2/colSq T)) := by
    unfold colDot colSq
    fun_prop
  change (∫⁻ S, F (colDot S T, colSq S - (colDot S T)^2/colSq T) ∂gaussian 0) = _
  rw [← lintegral_map hF hZ, slice_law T hq]
  exact slice_pair n hα hq f hf

private theorem full_pair (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, (∫⁻ r : ℝ × ℝ, ENNReal.ofReal (slice n α q r) * f (q,r)) ∂chiSqLaw (n+2)) =
      ∫⁻ p, f p ∂volume.withDensity (fun p => ENNReal.ofReal (pdf n α p)) := by
  have hd : Measurable (fun p => ENNReal.ofReal (pdf n α p)) :=
    (((density_meas (n+1)).comp measurable_fst).mul (slice_meas n hα)).ennreal_ofReal
  have hg : Measurable (gammaPDF ((((n+1:ℕ):ℝ)+1)/2) (1/2)) :=
    (density_meas (n+1)).ennreal_ofReal
  have hm : Measurable (fun q => ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (slice n α q r) * f (q,r)) :=
    ((slice_meas n hα).ennreal_ofReal.mul hf).lintegral_prod_right'
  rw [Laplace.chi_gamma (n+1), gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hg hm,
    lintegral_withDensity_eq_lintegral_mul _ hd hf, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    lintegral_prod _ (hd.mul hf).aemeasurable]
  apply lintegral_congr
  intro q
  simp only [Pi.mul_apply,gammaPDF]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hp : 0 ≤ density (n+1) q := gammaPDFReal_nonneg (by positivity) (by norm_num) q
  simp only [pdf,ENNReal.ofReal_mul hp,mul_assoc]
  rfl

/-- The signed chart (q,z,s₀) in eq:density has exactly the printed
joint density with respect to three-dimensional Lebesgue measure. -/
theorem joint (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    (columnsLaw 0 0).map (toCoords n α) =
      volume.withDensity (fun p => ENNReal.ofReal (pdf n α p)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable (fun q => ∫⁻ r : ℝ × ℝ, ENNReal.ofReal (slice n α q r) * f (q,r)) :=
    ((slice_meas n hα).ennreal_ofReal.mul hf).lintegral_prod_right'
  have hz : Measurable (colSq : (Fin (n+2) → ℝ) → ℝ) := by unfold colSq; fun_prop
  rw [lintegral_map hf (coords_meas n hα),columnsLaw,← full_pair n hα f hf,chiSqLaw,
    lintegral_map hm hz]
  rw [lintegral_prod_symm _ (show Measurable (fun p => f (toCoords n α p)) from
    hf.comp (coords_meas n hα)).aemeasurable]
  exact lintegral_congr_ae ((norm_positive_ae (0:Fin (n+2))).mono fun T hT =>
    slice_integral hα T hT f hf)

theorem pdf_even (n : ℕ) (α q z s₀ : ℝ) :
    pdf n α (q,-z,s₀) = pdf n α (q,z,s₀) := by
  simp [pdf,slice,normal,base]

theorem pdf_cont (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (p : ℝ × ℝ × ℝ) (hq : 0 < p.1)
    (hd : 0 < base n α p.1 p.2.1 + p.2.2) : ContinuousAt (pdf n α) p := by
  have hc := critical_positive n hα p.1
  have hm := critical_continuous n hα
  have hp : 0 < 2 * Real.pi * p.1 := by positivity
  have hb : ContinuousAt (fun r : ℝ × ℝ × ℝ => base n α r.1 r.2.1 + r.2.2) p := by
    unfold base
    fun_prop (disch := first | exact hq.ne' | exact hc.ne')
  have hn : ContinuousAt (fun r : ℝ × ℝ × ℝ => normal r.1 r.2.1) p := by
    unfold normal
    fun_prop (disch := positivity)
  exact ((CalDerivative.density_cont (n+1) hq).comp continuousAt_fst).mul
    (hn.mul ((CalDerivative.density_cont n hd).comp (f:=fun r : ℝ × ℝ × ℝ => base n α r.1 r.2.1 + r.2.2) hb))

end CLRT.SignedDensity

