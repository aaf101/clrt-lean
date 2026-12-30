module

public import CLRT.FisherWeightedSlope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

namespace Window

variable {z m : ℝ}

def width (a C m d : ℝ) := m * (1+d) * cap a C d

def strip (a C m c : ℝ) (p : ℝ × ℝ) :=
  if p.1 ∈ Icc (c-width a C m p.2) (c+width a C m p.2) then a^2 * width a C m p.2 else 0

theorem strip_nonneg (a C c : ℝ) (hm : 0 ≤ m) (y : ℝ) (hd : 0 ≤ d) :
    0 ≤ strip a C m c (y,d) := by
  unfold strip width cap
  dsimp only
  split <;> positivity

private theorem width_nonneg (a C : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d) :
    0 ≤ width a C m d := by unfold width cap; positivity

private theorem strip_measurable (a C m c : ℝ) : Measurable (strip a C m c) := by
  unfold strip width cap
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  simp only [mem_Icc,Set.ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

private theorem width_trivial (a C m c d : ℝ) :
    (∫ y, strip a C m c (y,d) ∂chiSqLaw 1) =
      (chiSqLaw 1).real (Icc (c-width a C m d) (c+width a C m d)) * (a^2*width a C m d) := by
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [strip,indicator])

/-- The scale in the width after averaging over the residual. -/
def front (a C m : ℝ) := m * exp (a^2/8+16*C)

private theorem width_estimate (a C : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d) :
    width a C m d ≤ 16 * front a C m * exp (d/8) := by
  have h : 1+d ≤ 16 * exp (d/16) := by linarith [add_one_le_exp (d/16)]
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (d/32)).le
  rw [mul_assoc 16,← exp_add] at h'
  have hb := h'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show d/16+d/32 ≤ d/8 by linarith)) (by norm_num))
  unfold width cap
  rw [exp_add]
  have h₁ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ front a C m by unfold front; positivity)
  unfold front at *
  linarith only [h₁]

private theorem strip_integrable (n : ℕ) (a C c : ℝ) (hm : 0 ≤ m) :
    Integrable (strip a C m c) ((chiSqLaw 1).prod (chiSqLaw n)) := by
  have hi := ((chi_exp_integrable n).const_mul (a^2*(16*front a C m))).comp_snd (chiSqLaw 1)
  refine hi.mono' (strip_measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (chiSqLaw_nonneg n)] with p hp
  rw [norm_of_nonneg (strip_nonneg a C c hm p.1 hp)]
  have h₁ : 0 ≤ front a C m := by unfold front; positivity
  have hh := (width_estimate a C hm hp).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show p.2/8 ≤ p.2/4 by linarith)) (by positivity))
  unfold strip
  rw [mul_assoc (a^2)]
  split
  · exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  · positivity

private theorem strip_slice (a C : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hz : 0 < z) (hc : z ≤ √c) :
    (∫ y, strip a C m c (y,d) ∂chiSqLaw 1) ≤
    (4/z * a^2 * (16*front a C m)^2) * exp (d/4) := by
  rw [width_trivial]
  have hw := width_nonneg a C hm hd
  have h := chi_strip hz (hc.trans (sqrt_le_sqrt (le_add_of_nonneg_right hw)))
    (show 0 ≤ 2*width a C m d by positivity)
  rw [show c+width a C m d-2*width a C m d = c-width a C m d by ring] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  have hh := pow_le_pow_left₀ hw (width_estimate a C hm hd) 2
  rw [mul_pow, sq (exp _),← exp_add,show d/8+d/8 = d/4 by ring] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4/z*a^2 by positivity)
  rw [div_eq_mul_inv 2 z,div_eq_mul_inv 4 z]
  rw [div_eq_mul_inv 4 z] at hh'
  linarith only [hh']

theorem projected_strip_bound (n : ℕ) (a C : ℝ) (hm : 0 ≤ m)
    (hz : 0 < z) (hc : z ≤ √c) (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    let g := fun S => strip a C m c ((colDot v S)^2,perp v S)
    Integrable g (Conditional.gaussian 0) ∧
      (∫ S, g S ∂Conditional.gaussian 0) ≤
        (4/z * a^2 * (16*front a C m)^2) * (∫ d, exp (d/4) ∂chiSqLaw n) := by
  intro g
  let p := fun S => ((colDot v S)^2,perp v S)
  have hmeas : Measurable p := by unfold p perp colSq colDot; fun_prop
  have hi := strip_integrable n a C c hm
  constructor
  · rw [← Switch.joint_squares v hv] at hi
    exact hi.comp_measurable hmeas
  · unfold g
    rw [← integral_map_of_stronglyMeasurable hmeas
        (strip_measurable _ _ _ _).stronglyMeasurable,
      show (Conditional.gaussian 0).map p = _ from Switch.joint_squares v hv,
      integral_prod_symm _ hi,← integral_const_mul]
    exact integral_mono_ae hi.integral_prod_right ((chi_exp_integrable n).const_mul _)
      ((chiSqLaw_nonneg n).mono fun _ hd => strip_slice a C hm hd hz hc)

end Window

end CLRT.Fisher

