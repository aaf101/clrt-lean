module

public import CLRT.FirstDensityDef
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.FirstOrder.Band
open Inversion

def lengthAt (C : Coordinates) (s t : ℝ) := C.r₂ / (t-C.slope*s)

def inverse (C : Coordinates) (s : ℝ) :=
  C.β₀ + lengthAt C s (branch C s)*s/C.r₁

variable (C : Coordinates)

theorem inverse_zero : inverse C 0 = C.β₀ := by simp [inverse]

private theorem branch_zero : branch C 0 = C.r₂ / |C.r₂| := by simp [branch]

theorem inverse_measurable : Measurable (inverse C) := by
  have hb := branch_continuous C
  unfold inverse lengthAt
  fun_prop

theorem inverse_smooth : ContDiffAt ℝ 1 (inverse C) 0 := by
  have hb : ContDiffAt ℝ 1 (branch C) 0 := by
    unfold branch
    fun_prop (disch := norm_num)
  have he : branch C 0 - C.slope * 0 ≠ 0 := by
    rw [mul_zero,sub_zero,branch_zero]
    exact div_ne_zero C.hr₂ (abs_ne_zero.mpr C.hr₂)
  unfold inverse lengthAt
  fun_prop (disch := first | exact he | exact C.hr₁)

private theorem branch_unit {s : ℝ} (hs : |s| < 1) :
    s^2 + (branch C s)^2 = 1 := by
  have hu : 0 ≤ 1-s^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one s).mpr hs.le)
  rw [branch,mul_pow,div_pow,sq_abs,div_self (pow_ne_zero _ C.hr₂),
    Real.sq_sqrt hu,one_mul,add_sub_cancel]


private theorem branch_sides :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < lengthAt C s (branch C s) ∧ lengthAt C s (-branch C s) < 0 := by
  have hb := branch_continuous C
  have hn : C.r₂ / |C.r₂| ≠ 0 := div_ne_zero C.hr₂ (abs_ne_zero.mpr C.hr₂)
  have hp : ContinuousAt (fun s => lengthAt C s (branch C s)) 0 := by
    unfold lengthAt
    fun_prop (disch := simpa [branch_zero] using hn)
  have hm : ContinuousAt (fun s => lengthAt C s (-branch C s)) 0 := by
    unfold lengthAt
    fun_prop (disch := simpa [branch_zero] using hn)
  have h : C.r₂ / (C.r₂ / |C.r₂|) = |C.r₂| := by field_simp [C.hr₂]
  have h₁ : 0 < lengthAt C 0 (branch C 0) := by
    simpa [lengthAt,branch_zero,h] using abs_pos.mpr C.hr₂
  have h₂ : lengthAt C 0 (-branch C 0) < 0 := by
    simpa [lengthAt,branch_zero,div_neg,h] using abs_pos.mpr C.hr₂
  exact (hp.eventually (lt_mem_nhds h₁)).and (hm.eventually (gt_mem_nhds h₂))

private theorem length_coefficient (β : ℝ) :
    lengthAt C (coefficient C β).1 (coefficient C β).2 = axisNorm C β := by
  have h := C.recover_strength β 1
  rw [one_mul] at h
  rw [lengthAt,coefficient]
  dsimp only
  rw [← mul_div_assoc,← sub_div,h]
  field_simp [C.hr₂,(axisNorm_pos C β).ne']

private theorem recover_coefficient (β : ℝ) :
    C.β₀ + lengthAt C (coefficient C β).1 (coefficient C β).2 *
      (coefficient C β).1/C.r₁ = β := by
  rw [length_coefficient,coefficient]
  dsimp only
  rw [mul_div_cancel₀ _ (axisNorm_pos C β).ne',Coordinates.a,one_mul,
    mul_div_cancel_left₀ _ C.hr₁,add_sub_cancel]


private theorem a_inverse (s : ℝ) :
    C.a (inverse C s) 1 = lengthAt C s (branch C s)*s := by
  unfold inverse Coordinates.a
  rw [add_sub_cancel_left,one_mul,mul_div_cancel₀ _ C.hr₁]

private theorem b_inverse {s : ℝ} (hp : 0 < lengthAt C s (branch C s)) :
    C.b (inverse C s) 1 = lengthAt C s (branch C s)*branch C s := by
  have hn : branch C s-C.slope*s ≠ 0 := fun h => by
    simp [lengthAt,h] at hp
  have h : lengthAt C s (branch C s) * (branch C s-C.slope*s) = C.r₂ :=
    div_mul_cancel₀ _ hn
  have he := C.recover_strength (inverse C s) 1
  rw [a_inverse,one_mul] at he
  linarith only [h,he]

private theorem coefficient_inverse {s : ℝ} (hs : |s| < 1)
    (hp : 0 < lengthAt C s (branch C s)) :
    coefficient C (inverse C s) = (s,branch C s) := by
  have h : axisNorm C (inverse C s) = lengthAt C s (branch C s) := by
    rw [axisNorm,a_inverse,b_inverse C hp,mul_pow,mul_pow,← mul_add,branch_unit C hs,
      mul_one,Real.sqrt_sq hp.le]
  rw [coefficient,h,a_inverse,b_inverse C hp,mul_div_cancel_left₀ _ hp.ne',
    mul_div_cancel_left₀ _ hp.ne']

/-- Both inverse identities on one neighborhood of zero. Uniqueness is
global in β, so no remote coefficient contributes a second branch. -/
theorem chart :
    ∀ᶠ s in 𝓝 (0:ℝ), coefficient C (inverse C s) = (s,branch C s) ∧
      DifferentiableAt ℝ (inverse C) s ∧
      ∀ β, (coefficient C β).1 = s → (coefficient C β).2 = branch C s ∧ inverse C s = β := by
  filter_upwards [branch_sides C,
    (inverse_smooth C).eventually (by norm_num),
    (continuous_abs.continuousAt (x := (0:ℝ))).eventually
      (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with s h hd hs
  refine ⟨coefficient_inverse C hs h.1,hd.differentiableAt one_ne_zero,?_⟩
  intro β he
  have hu := coefficient_unit C β
  rw [he] at hu
  have hv : (coefficient C β).2^2 = (branch C s)^2 := by linarith only [hu,branch_unit C hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hv|hv
  · refine ⟨hv,?_⟩
    have hh := recover_coefficient C β
    rw [he,hv] at hh
    exact hh
  · have hh := length_coefficient C β
    rw [he,hv] at hh
    exact False.elim (h.2.not_ge ((axisNorm_pos C β).le.trans_eq hh.symm))

end CLRT.FirstOrder.Band

