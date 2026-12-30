module

public import CLRT.SwitchLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Shells of positive probability in the comparison of `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Reserve.Shell
open Conditional Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b c l L M η z : ℝ}

def region (n : ℕ) (b l : ℝ) : Set (Fin (n+2) → ℝ) :=
  (fun T => Real.sqrt (colSq T)) ⁻¹' Icc (b+l) (b+l+3)

theorem region_measurable (n : ℕ) (b l : ℝ) : MeasurableSet (region n b l) :=
  measurableSet_Icc.preimage (by unfold colSq; fun_prop)

def mass (n : ℕ) (l : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (chiSqLaw (n+1))).real (Ioo l (l+1) ×ˢ Ioo 0 1)

theorem mass_pos (n : ℕ) (l : ℝ) : 0 < mass n l := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Measure.prod_prod]
  have h : 0 < gaussianReal 0 1 (Ioo l (l+1)) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith)))
  exact (ENNReal.mul_pos h.ne' (chiSqLaw_interval n le_rfl zero_lt_one).ne').ne'

/-- The lower bound does not depend on the shift magnitude or direction. -/
theorem mass_le (hu : colSq u = 1) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    mass n l ≤ (gaussian (b • u)).real (region n b l) := by
  have hm : MeasurableSet (Real.sqrt ⁻¹' Icc (b+l) (b+l+3)) :=
    measurableSet_Icc.preimage Real.continuous_sqrt.measurable
  unfold mass region
  rw [Measure.real_def, Measure.real_def]
  change _ ≤ (gaussian (b • u) (colSq ⁻¹' (Real.sqrt ⁻¹' Icc (b+l) (b+l+3)))).toReal
  rw [← Measure.map_apply (by unfold colSq; fun_prop) hm, Switch.q_law u hu b,
    Measure.map_apply (by fun_prop) hm]
  refine measureReal_mono ?_
  rintro ⟨y,d⟩ ⟨⟨hy,hy'⟩,hd,hd'⟩
  change b+l ≤ Real.sqrt ((b+y)^2+d) ∧ Real.sqrt ((b+y)^2+d) ≤ b+l+3
  have he : (b+l)^2 ≤ (b+y)^2 := by gcongr
  have he' : (b+y)^2 ≤ (b+l+1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact ⟨(Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith),
    (Real.sqrt_le_iff).mpr ⟨by positivity,by linarith⟩⟩

def low (n : ℕ) (b η : ℝ) : Set (Fin (n+2) → ℝ) :=
  (fun T => Real.sqrt (colSq T)) ⁻¹' Iio ((1-η)*b)

theorem low_measurable (n : ℕ) (b η : ℝ) : MeasurableSet (low n b η) :=
  measurableSet_Iio.preimage (by unfold colSq; fun_prop)

/-- A fixed exponential tilt suffices to absorb the discarded tail. -/
theorem low_mass (hu : colSq u = 1) (b η : ℝ) {H : ℝ} (hH : 0 < H) :
    (gaussian (b • u)).real (low n b η) ≤ Real.exp (H^2/2 - H*η*b) := by
  have he : colDot u (b • u) = b := by
    calc
      _ = b * colSq u := by
        simp only [colDot,colSq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = b := by rw [hu,mul_one]
  have hp : MeasurePreserving (colDot u) (gaussian (b • u)) (gaussianReal b 1) :=
    ⟨by unfold colDot; fun_prop,by rw [projection_law _ hu,he]⟩
  have hi : Integrable (fun T => Real.exp (-H*colDot u T)) (gaussian (b • u)) :=
    hp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (-H))
  have hi' : (∫ T, Real.exp (-H*colDot u T) ∂gaussian (b • u)) = Real.exp (b*(-H)+(-H)^2/2) := by
    have hm : Measurable (fun y : ℝ => Real.exp (-H*y)) := by fun_prop
    rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
    change mgf id (gaussianReal b 1) (-H) = _
    rw [mgf_id_gaussianReal]
    simp
  rw [← integral_indicator_one (low_measurable n b η),
    show H^2/2-H*η*b = H*((1-η)*b) + (b*(-H)+(-H)^2/2) by ring,
    Real.exp_add,← hi',← integral_const_mul]
  refine integral_mono ((integrable_const 1).indicator (low_measurable n b η)) (hi.const_mul _)
    fun T => ?_
  rw [← Real.exp_add]
  by_cases h : T ∈ low n b η
  · rw [indicator_of_mem h,Pi.one_apply,Real.one_le_exp_iff]
    change Real.sqrt (colSq T) < (1-η)*b at h
    have hj : colDot u T < (1-η)*b := lt_of_le_of_lt ((le_abs_self _).trans
      ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (sub_nonneg.mp (perp_mem u T hu).1)))) h
    linarith only [mul_lt_mul_of_pos_left hj hH]
  · rw [indicator_of_notMem h]
    exact (Real.exp_pos _).le

end CLRT.Reserve.Shell
