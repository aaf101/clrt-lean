module

public import CLRT.RotationAverageGroup
public import CLRT.Independence
import Mathlib.Tactic.FunProp

/-! Gaussian disintegration along rays in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.Polar
open Conditional RotationAverage

variable {k n : ℕ}

private theorem haar_const (f : Test (Fin k → ℝ)) (u v : Fin k → ℝ) (h : colSq u = colSq v) :
    (∫ H, f.reject (act H u) ∂uniform k) = ∫ H, f.reject (act H v) ∂uniform k := by
  obtain ⟨G,hG⟩ := rotate_exists u v h
  have he := integral_mul_right_eq_self (μ := uniform k)
    (fun H => f.reject (act H u)) (Unitary.linearIsometryEquiv.symm G)
  simp only [act_trans,hG] at he
  exact he.symm

private theorem haar_average (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ H : Orthogonal k, μ.map (act H) = μ) (f : Test (Fin k → ℝ)) :
    (∫ s, ∫ H, f.reject (act H s) ∂uniform k ∂μ) = ∫ s, f.reject s ∂μ := by
  let G : Test ((Fin k → ℝ) × Orthogonal k) :=
    ⟨fun p => f.reject (act p.2 p.1),
      f.measurable.comp (act_continuous.measurable.comp measurable_swap),fun _ => f.bounds _⟩
  rw [integral_integral_swap (G.integrable (μ.prod (uniform k)))]
  have he (H : Orthogonal k) : (∫ s, f.reject (act H s) ∂μ) = ∫ s, f.reject s ∂μ := by
    rw [← integral_map_of_stronglyMeasurable (show Measurable (act H) from rotate_measurable _)
      f.measurable.stronglyMeasurable,hμ]
  simp only [he,integral_const,probReal_univ,one_smul]

/-- The orbit of each unit vector has the same law as a normalized Gaussian. -/
theorem haar_unit (f : Test (Fin k → ℝ)) (j : Fin k) (u : Fin k → ℝ) (hu : colSq u = 1) :
    (∫ H, f.reject (act H u) ∂uniform k) = ∫ v, f.reject v ∂directions k := by
  rw [← haar_average (directions k) (fun H => directions_rotate _)]
  have he : (fun v => ∫ H, f.reject (act H v) ∂uniform k) =ᵐ[directions k]
      fun _ => ∫ H, f.reject (act H u) ∂uniform k :=
    (directions_unit j).mono fun v hv => haar_const f v u (hv.trans hu.symm)
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

def compose (p : (Fin k → ℝ) × ℝ) : Fin k → ℝ := Real.sqrt p.2 • p.1

theorem compose_measurable : Measurable (compose (k := k)) :=
  measurable_snd.sqrt.smul measurable_fst

private theorem haar_radius (f : Test (Fin k → ℝ)) (j : Fin k)
    (S : Fin k → ℝ) (hS : 0 < colSq S) :
    (∫ H, f.reject (act H S) ∂uniform k) =
      ∫ v, f.reject (compose (v,colSq S)) ∂directions k := by
  let F : Test (Fin k → ℝ) := ⟨fun v => f.reject (compose (v,colSq S)),
    f.measurable.comp (compose_measurable.comp (measurable_id.prodMk measurable_const)),
    fun _ => f.bounds _⟩
  have he := haar_unit F j (direction S) (by
    rw [direction,colSq_smul,inv_pow,Real.sq_sqrt hS.le,inv_mul_cancel₀ hS.ne'])
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine ae_of_all _ fun H => ?_
  simp only [F,compose,act,direction,rotate_smul,smul_inv_smul₀ (Real.sqrt_pos.mpr hS).ne']

theorem test_formula (f : Test (Fin k → ℝ)) (j : Fin k) :
    (∫ S, f.reject S ∂gaussian 0) =
      ∫ p, f.reject (compose p) ∂(directions k).prod (chiSqLaw k) := by
  let F : Test ((Fin k → ℝ) × ℝ) := ⟨fun p => f.reject (compose p),
    f.measurable.comp compose_measurable,fun _ => f.bounds _⟩
  have hm : Measurable (fun q => ∫ v, f.reject (compose (v,q)) ∂directions k) :=
    F.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have he : (fun S => ∫ H, f.reject (act H S) ∂uniform k) =ᵐ[gaussian 0]
      fun S => ∫ v, f.reject (compose (v,colSq S)) ∂directions k :=
    (norm_positive_ae j).mono (haar_radius f j)
  rw [← haar_average (gaussian 0) (fun H => rotate_gaussian _),
    integral_congr_ae he,integral_prod_symm _ (F.integrable _),chiSqLaw,
    integral_map_of_stronglyMeasurable (by unfold colSq; fun_prop) hm.stronglyMeasurable]

/-- `sec:angular`. An independent uniform direction and chi-square squared
length reconstruct a standard Gaussian. This works also in dimension one. -/
theorem gaussian_law (j : Fin k) :
    ((directions k).prod (chiSqLaw k)).map compose = gaussian 0 := by
  ext A hA
  let f : Test (Fin k → ℝ) := ⟨A.indicator 1,measurable_one.indicator hA,
    fun _ => by simp only [indicator,Pi.one_apply]; split <;> simp⟩
  have hp := (Measure.isProbabilityMeasure_map_iff
    (μ := (directions k).prod (chiSqLaw k)) compose_measurable.aemeasurable).mpr inferInstance
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change Measure.real _ A = Measure.real _ A
  rw [← integral_indicator_one hA, ← integral_indicator_one hA (μ := gaussian 0),
    integral_map_of_stronglyMeasurable compose_measurable
      (measurable_one.indicator hA).stronglyMeasurable]
  exact (test_formula f j).symm

end CLRT.Polar
