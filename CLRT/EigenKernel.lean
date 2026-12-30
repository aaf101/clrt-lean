module

public import CLRT.EigenOperator
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integral kernel and first derivative of the inverse operator in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

private theorem interchange (hx : x ≤ C) (f : H C) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ r in x..C, g r * ⟪step C r,f⟫) =
      ∫ z, (∫ r in max x z..C, g r) * f z ∂law C := by
  let V := {p : ℝ × ℝ | p.2 ≤ p.1}
  let F := V.indicator (fun p : ℝ × ℝ => g p.1 * f p.2)
  have hi : Integrable F ((volume.restrict (Icc x C)).prod (law C)) :=
    (Integrable.mul_prod hg.integrableOn_Icc (integrable_H f)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have h₁ (r : ℝ) : g r * ⟪step C r,f⟫ = ∫ z, F (r,z) ∂law C := by
    rw [step_inner,← integral_const_mul,← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (ae_of_all _ fun z => by rfl)
  have h₂ (z : ℝ) (hz : z ≤ C) :
      (∫ r in max x z..C, g r) * f z = ∫ r in Icc x C, F (r,z) := by
    rw [intervalIntegral.integral_of_le (max_le hx hz),← integral_Icc_eq_integral_Ioc,
      ← integral_mul_const,show Icc (max x z) C = Ici z ∩ Icc x C by
        ext t; simp only [mem_Icc,max_le_iff,mem_inter_iff,mem_Ici]; tauto,
      ← Measure.restrict_restrict measurableSet_Ici,← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (ae_of_all _ fun r => by rfl)
  rw [intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  simp_rw [h₁]
  rw [← integral_prod F hi, integral_prod_symm F hi]
  exact integral_congr_ae ((law_ae C).mono fun z hz => (h₂ z hz.2).symm)


def kernel (C x z : ℝ) := ∫ r in max x z..C, 2/weight r

def solution (f : H C) (x : ℝ) := ∫ r in x..C, 2/weight r * ⟪step C r,f⟫

theorem solution_kernel (f : H C) (hx : x ≤ C) :
    solution f x = ∫ z, kernel C x z * f z ∂law C :=
  interchange hx f (continuous_const.div weight_cont (fun r => (weight_pos r).ne'))

theorem solution_end (f : H C) : solution f C = 0 := by simp [solution]

theorem integrand_cont (f : H C) :
    Continuous (fun r => 2/weight r * ⟪step C r,f⟫) :=
  (continuous_const.div weight_cont (fun r => (weight_pos r).ne')).mul
    ((step_cont C).inner continuous_const)

theorem solution_hasDeriv (f : H C) (x : ℝ) :
    HasDerivAt (solution f) (-(2/weight x * ⟪step C x,f⟫)) x :=
  intervalIntegral.integral_hasDerivAt_left ((integrand_cont f).intervalIntegrable _ _)
    (integrand_cont f).stronglyMeasurable.stronglyMeasurableAtFilter
      (integrand_cont f).continuousAt

theorem solution_cont (f : H C) : Continuous (solution f) :=
  continuous_iff_continuousAt.mpr fun x => (solution_hasDeriv f x).continuousAt

theorem mem_H (C : ℝ) {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 (law C) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := C)).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable B ((law_ae C).mono hB)


theorem green_apply (hC : 0 < C) (f : H C) :
    green C f = (mem_H C (solution_cont f)).toLp (solution f) := by
  apply ext_inner_left ℝ
  intro g
  rw [green_form,L2.inner_def,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hC.le]
  have he := interchange hC.le g (integrand_cont f)
  simp only [mul_assoc] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [law_ae C,(mem_H C (solution_cont f)).coeFn_toLp] with x hx h
  simp only [max_eq_right hx.1,h,solution]
  rfl

theorem green_solution (hC : 0 < C) (f : H C) :
    (fun x => green C f x) =ᵐ[law C] solution f := by
  rw [green_apply hC]
  exact (mem_H C (solution_cont f)).coeFn_toLp

/-- Weighted integral kernel of the Green operator in `eq:profile`. -/
theorem green_kernel (hC : 0 < C) (f : H C) :
    ∀ᵐ x ∂law C, green C f x = ∫ z in (0:ℝ)..C, weight z * (kernel C x z * f z) := by
  filter_upwards [law_ae C,green_solution hC f] with x hx he
  rw [he,solution_kernel f hx.2,integral_law,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hC.le]


theorem step_interval (f : H C) (hx : x ∈ Icc 0 C) :
    ⟪step C x,f⟫ = ∫ z in (0:ℝ)..x, weight z * f z := by
  rw [step_inner,← integral_indicator measurableSet_Iic,integral_law]
  have he : (fun z => weight z * (Iic x).indicator (fun t => f t) z) =
      (Iic x).indicator (fun z => weight z * f z) := by
    ext t
    by_cases ht : t ∈ Iic x <;> simp [ht]
  have hh : Iic x ∩ Icc 0 C = Icc 0 x := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    hh,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hx.1]

theorem flux (f : H C) (hx : x ∈ Icc 0 C) :
    weight x * deriv (solution f) x = -2 * ∫ z in (0:ℝ)..x, weight z * f z := by
  rw [(solution_hasDeriv f x).deriv,step_interval f hx]
  field_simp [(weight_pos x).ne']

theorem neumann (hC : 0 < C) (f : H C) : deriv (solution f) 0 = 0 := by
  have h := flux f (left_mem_Icc.mpr hC.le)
  simp only [intervalIntegral.integral_same,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (weight_pos _).ne'

/-- The weighted quadratic form equals the derivative energy, `eq:profile`. -/
theorem green_energy (hC : 0 < C) (f : H C) :
    ⟪f,green C f⟫ = (1/2) * ∫ r in (0:ℝ)..C, weight r * (deriv (solution f) r)^2 := by
  rw [green_form,intervalIntegral.integral_of_le hC.le,integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [(solution_hasDeriv f r).deriv]
  field_simp [(weight_pos r).ne']

end CLRT.Eigen

