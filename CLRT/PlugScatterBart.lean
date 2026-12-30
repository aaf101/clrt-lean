module

public import CLRT.PlugScatterDefs
public import CLRT.PlugAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Density in independent orthogonalization coordinates in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

instance (k : ℕ) : IsProbabilityMeasure (bartLaw k) := by unfold bartLaw; infer_instance

private theorem chi_positive (n : ℕ) : ∀ᵐ x ∂chiSqLaw (n+1), 0 < x := by
  unfold chiSqLaw
  have hm : Measurable (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
  exact norm_positive_ae 0

theorem bart_positive (hk : 2 ≤ k) : ∀ᵐ q ∂bartLaw k, q ∈ positive := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  unfold bartLaw
  exact (Measure.quasiMeasurePreserving_fst.ae (chi_positive (n+1))).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (chi_positive n)))

theorem positive_measurable : MeasurableSet positive :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))


private def bartDens (k : ℕ) (q : Mat) : ℝ≥0∞ :=
  gammaPDF ((k:ℝ)/2) (1/2) q.1 *
    (gaussianPDF 0 1 q.2.1 * gammaPDF (((k:ℝ)-1)/2) (1/2) q.2.2)

private theorem density_prod (n : ℕ) :
    bartLaw (n+2) = volume.withDensity (bartDens (n+2)) := by
  have hg (s : ℝ) : Measurable (gammaPDF s (1/2)) :=
    (measurable_gammaPDFReal s (1/2)).ennreal_ofReal
  have ht : Measurable (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 *
      gammaPDF (((n:ℝ)+1)/2) (1/2) p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul ((hg _).comp measurable_snd)
  rw [bartLaw,show n+2-1=n+1 by omega,Laplace.chi_gamma (n+1),Laplace.chi_gamma n,
    gaussianReal_of_var_ne_zero _ one_ne_zero,gammaMeasure,gammaMeasure,
    prod_withDensity (measurable_gaussianPDF _ _) (hg _),prod_withDensity (hg _) ht,
    ← Measure.volume_eq_prod,← Measure.volume_eq_prod]
  congr 1
  ext q
  unfold bartDens
  push_cast
  ring_nf


private theorem bartReal_eq (k : ℕ) {q : Mat} (hq : q ∈ positive) :
    gammaPDFReal ((k:ℝ)/2) (1/2) q.1 *
      (gaussianPDFReal 0 1 q.2.1 * gammaPDFReal (((k:ℝ)-1)/2) (1/2) q.2.2) =
    √q.1 * wishart k (bart q) := by
  have h₀ : 0 < q.1 := hq.1
  have h₁ : 0 < q.2.2 := hq.2
  have hx : q.1 ^ ((k:ℝ)/2-1) = √q.1 * q.1 ^ (((k:ℝ)-3)/2) := by
    rw [sqrt_eq_rpow,← rpow_add h₀]
    congr 1
    ring
  have he : exp (-(q.1+(q.2.1^2+q.2.2))/2) =
      exp (-(1/2*q.1)) * (exp (-(q.2.1^2)/2) * exp (-(1/2*q.2.2))) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [wishart,det_bart hq,Real.mul_rpow h₀.le h₁.le]
  simp only [bart,gammaPDFReal,ite_eq_left h₀.le,ite_eq_left h₁.le,gaussianPDFReal,
    NNReal.coe_one,mul_one,sub_zero,hx,he,
    show ((k:ℝ)-1)/2-1 = ((k:ℝ)-3)/2 by ring]
  unfold constant gammaNorm
  ring


/-- `sec:pluglik`. The independent-coordinate density equals the
Wishart density times the Jacobian in squared diagonal coordinates. -/
theorem bart_density (hk : 2 ≤ k) :
    bartLaw k = (volume.restrict positive).withDensity (fun q =>
      ENNReal.ofReal √q.1 * ENNReal.ofReal (wishart k (bart q))) := by
  have he : bartLaw k = volume.withDensity (bartDens k) := by
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    exact density_prod _
  rw [← Measure.restrict_eq_self_of_ae_mem (bart_positive hk),he,
    restrict_withDensity positive_measurable]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem positive_measurable] with q hq
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hv := gammaPDFReal_nonneg (show 0 < (k:ℝ)/2 by linarith)
    (by norm_num : (0:ℝ) < 1/2) q.1
  have hw := gammaPDFReal_nonneg (show 0 < ((k:ℝ)-1)/2 by linarith)
    (by norm_num : (0:ℝ) < 1/2) q.2.2
  dsimp only [bartDens,gaussianPDF,gammaPDF]
  rw [← ENNReal.ofReal_mul' hw,← ENNReal.ofReal_mul hv,bartReal_eq k hq,
    ENNReal.ofReal_mul (sqrt_nonneg _)]

end CLRT.Plug
