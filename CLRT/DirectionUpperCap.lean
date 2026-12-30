module

public import CLRT.SphereEquivalent
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small cap mass from the spherical exponential

The estimate in `eq:Fasymptotic` at two scales supplies the lower cap
bound used in the low-dimensional part of `sec:fisher`.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.DirectionUpper

variable {k ν : ℕ} {v u : Fin k → ℝ} {t : ℝ}

def gap (v u : Fin k → ℝ) := 1 - colDot u v

theorem dot_bound (hv : colSq v = 1) (hu : colSq u = 1) : |colDot u v| ≤ 1 := by
  have h : (colDot u v)^2 ≤ colSq u * colSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu,hv] at h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem gap_nonneg (hv : colSq v = 1) (hu : colSq u = 1) : 0 ≤ gap v u :=
  sub_nonneg.mpr ((le_abs_self _).trans (dot_bound hv hu))

theorem gap_meas (v : Fin k → ℝ) : Measurable (gap v) := by
  unfold gap colDot
  fun_prop

def tilt (v : Fin k → ℝ) (t : ℝ) (u : Fin k → ℝ) := Real.exp (-t * gap v u)

theorem tilt_int (j : Fin k) (hv : colSq v = 1) (ht : 0 ≤ t) :
    Integrable (tilt v t) (directions k) := by
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_const.mul (gap_meas v)).exp.aestronglyMeasurable) ?_
  refine (directions_unit j).mono fun u hu => ?_
  change ‖Real.exp (-t * gap v u)‖ ≤ (1:ℝ)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (gap_nonneg hv hu)

theorem tilt_eq (j : Fin k) (hv : colSq v = 1) (t : ℝ) :
    (∫ u, tilt v t u ∂directions k) = Real.exp (-t) * sphereF j (t^2) := by
  have h := direction_average j (t • v)
  rw [colSq_smul,hv,mul_one] at h
  rw [← h,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [tilt,← Real.exp_add]
    apply congrArg Real.exp
    simp only [gap,colDot,Pi.smul_apply,smul_eq_mul,mul_left_comm _ t,← Finset.mul_sum]
    ring)

theorem scaled_tilt (ν : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun Y : ℝ => Y^ν * (Real.exp (-(Y^2)) * sphereF (0 : Fin (ν+1)) ((Y^2)^2)))
      atTop (𝓝 c) := by
  have ha := (SphereEquivalent.normalized_limit (0 : Fin (ν+1))).comp
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  refine ⟨_,?_,ha.congr' ?_⟩
  · have hg := Real.Gamma_pos_of_pos (show (0:ℝ) < ((ν+1:ℕ):ℝ)/2 by positivity)
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hy
  dsimp only [Function.comp_apply]
  have he : (Y^2)^((((ν+1:ℕ):ℝ)-1)/2) = Y^ν := by
    rw [← Real.rpow_natCast_mul hy.le]
    simp [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  ring

def cap (v : Fin k → ℝ) (w : ℝ) := {u | gap v u ≤ w}

theorem cap_meas (v : Fin k → ℝ) (w : ℝ) : MeasurableSet (cap v w) :=
  measurableSet_le (gap_meas v) measurable_const

private theorem cap_compare (j : Fin k) (hv : colSq v = 1) (Y w : ℝ) :
    (∫ u, tilt v ((2*Y)^2) u ∂directions k) ≤ (directions k).real (cap v w) +
      Real.exp (-3*Y^2*w) * (∫ u, tilt v (Y^2) u ∂directions k) := by
  have hi := (integrable_const (μ := directions k) (1:ℝ)).indicator (cap_meas v w)
  have hi' := (tilt_int j hv (sq_nonneg Y)).const_mul (Real.exp (-3*Y^2*w))
  have hc : (∫ u, (cap v w).indicator (fun _ => (1:ℝ)) u ∂directions k) =
      (directions k).real (cap v w) := by
    rw [integral_indicator (cap_meas v w),setIntegral_const,smul_eq_mul,mul_one]
  rw [← integral_const_mul,← hc,← integral_add hi hi']
  apply integral_mono_ae (tilt_int j hv (sq_nonneg _)) (hi.add hi')
  refine (directions_unit j).mono fun u hu => ?_
  dsimp only [Pi.add_apply]
  by_cases h : u ∈ cap v w
  · rw [indicator_of_mem h]
    exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (gap_nonneg hv hu)))
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · rw [indicator_of_notMem h,zero_add,tilt,tilt,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left
      (le_of_not_ge (show ¬ gap v u ≤ w from h)) (sq_nonneg Y)]

/-- Every cap of chord radius proportional to 1/R has at least
constant times R⁻ᵛ of the unit directional law. -/
theorem cap_lower (ν : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ v : Fin (ν+1) → ℝ, colSq v = 1 →
        c ≤ R^ν * (directions (ν+1)).real (cap v (ρ/R^2)) := by
  obtain ⟨c,hc,ha⟩ := scaled_tilt ν
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (show 0 < 3*ρ by positivity))
  obtain ⟨A,hA,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (eventually_le_nhds (show (0:ℝ) < 1/(8*2^ν) by positivity)))).exists
  have hs : Real.exp (-3*A^2*ρ) * (8*2^ν) ≤ 1 := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [show -3*A^2*ρ = -(3*ρ*A^2) by ring]
    exact hsmall
  have h₁ := ha.comp (tendsto_id.const_mul_atTop hA)
  have h₂ := ha.comp (tendsto_id.const_mul_atTop (show 0 < 2*A by positivity))
  refine ⟨c/4/(2*A)^ν,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),h₁.eventually (eventually_le_nhds
    (show c < 2*c by linarith)),h₂.eventually (eventually_ge_nhds (half_lt_self hc))]
    with R hR h₁ h₂
  intro v hv
  dsimp only [Function.comp_apply,id_eq] at h₁ h₂
  have h := cap_compare 0 hv (A*R) (ρ/R^2)
  rw [← mul_assoc 2 A,tilt_eq 0 hv,tilt_eq 0 hv,
    show -3*(A*R)^2*(ρ/R^2) = -3*A^2*ρ by field_simp] at h
  have hh := h₂.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_add] at hh
  rw [div_le_iff₀' (by positivity : 0 < (2*A)^ν)]
  have hs' := mul_le_mul_of_nonneg_right hs hc.le
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 2^ν * Real.exp (-3*A^2*ρ) by positivity)
  simp only [mul_pow] at hh h₃ ⊢
  linarith only [hh,hs',h₃]
end CLRT.DirectionUpper
