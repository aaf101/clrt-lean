module

public import CLRT.DirectionUpperCircle
public import CLRT.DirectionUpperDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic weight for the three-dimensional direction bound

The radius 1/R regularizes the logarithmic singularity at the center.
A chordal formulation supplies the two-point Lipschitz estimate for
`eq:fisher` without differentiating a cutoff.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology WithLp
namespace CLRT.DirectionUpper

variable {k : ℕ} {R : ℝ} {v u w : Fin k → ℝ}

def rad (v : Fin k → ℝ) (R : ℝ) (u : Fin k → ℝ) :=
  1/R + Real.sqrt (colSq (u-v))

def slope (v : Fin k → ℝ) (R : ℝ) (u : Fin k → ℝ) := 1 / rad v R u

def weight (v : Fin k → ℝ) (R : ℝ) (u : Fin k → ℝ) := Real.log (4 / rad v R u)

theorem slope_meas (v : Fin k → ℝ) (R : ℝ) : Measurable (slope v R) := by
  unfold slope rad colSq
  fun_prop

theorem weight_meas (v : Fin k → ℝ) (R : ℝ) : Measurable (weight v R) := by
  unfold weight rad colSq
  fun_prop

theorem rad_pos (v : Fin k → ℝ) (hR : 0 < R) (u : Fin k → ℝ) : 0 < rad v R u := by
  unfold rad
  positivity

private theorem rad_change (v : Fin k → ℝ) (R : ℝ) (u w : Fin k → ℝ) :
    rad v R w - rad v R u ≤ Real.sqrt (colSq (u-w)) := by
  have he (x y : Fin k → ℝ) : Real.sqrt (colSq (x-y)) =
      dist (toLp 2 x : Vec k) (toLp 2 y) := by
    rw [← norm_sq_col,toLp_sub,Real.sqrt_sq (norm_nonneg _),dist_eq_norm_sub]
  rw [rad,rad,add_sub_add_left_eq_sub,he,he,he,dist_comm (toLp 2 u) (toLp 2 w)]
  exact (le_abs_self _).trans (abs_dist_sub_le _ _ _)

private theorem log_change (v : Fin k → ℝ) (hR : 0 < R) (u w : Fin k → ℝ) :
    weight v R u - weight v R w ≤ Real.sqrt (colSq (u-w)) * slope v R u := by
  have hu := rad_pos v hR u
  have hw := rad_pos v hR w
  rw [weight,weight,Real.log_div (by norm_num) hu.ne',Real.log_div (by norm_num) hw.ne',
    sub_sub_sub_cancel_left,← Real.log_div hw.ne' hu.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hw hu)).trans
  rw [slope,mul_one_div,div_sub_one hu.ne']
  exact div_le_div_of_nonneg_right (rad_change v R u w) hu.le

theorem weight_change (v : Fin k → ℝ) (hR : 0 < R) (u w : Fin k → ℝ) :
    |weight v R u - weight v R w| ≤
      Real.sqrt (colSq (u-w)) * (slope v R u + slope v R w) := by
  have hh (x) : 0 ≤ slope v R x := (one_div_pos.mpr (rad_pos v hR x)).le
  rw [mul_add]
  refine abs_sub_le_iff.mpr ⟨le_add_of_le_of_nonneg (log_change v hR u w)
    (mul_nonneg (by positivity) (hh _)),le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (hh _)) ?_⟩
  have he : colSq (u-w) = colSq (w-u) := by
    rw [← norm_sq_col,← norm_sq_col,toLp_sub,toLp_sub,norm_sub_rev]
  rw [he]
  exact log_change _ hR _ _

theorem slope_range (v : Fin k → ℝ) (hR : 0 < R) (u : Fin k → ℝ) :
    slope v R u ∈ Icc (0:ℝ) R := by
  have hh := rad_pos v hR u
  refine ⟨(one_div_pos.mpr hh).le,(one_div_le hh hR).mpr ?_⟩
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem weight_range (hv : colSq v = 1) (hR : 1 ≤ R) (hu : colSq u = 1) :
    weight v R u ∈ Icc (0:ℝ) (4*slope v R u) := by
  have hr := zero_lt_one.trans_le hR
  have hp := rad_pos v hr u
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr ?_),?_⟩
  · have hg : gap v u ≤ 2 := by
      unfold gap
      linarith [(abs_le.mp (dot_bound hv hu)).1]
    rw [rad,chord_sq hv hu]
    have hq : Real.sqrt (2 * gap v u) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith [(div_le_one hr).mpr hR]
  · rw [weight,slope,mul_one_div]
    exact Real.log_le_self (by positivity)

/-- On the cap of interest the gain receives at least logarithmic
weight before squaring. -/
theorem weight_cap (hv : colSq v = 1) (hu : colSq u = 1) (hR : 0 < R)
    (hx : u ∈ cap v (1/R^2)) : Real.log R ≤ weight v R u := by
  have hg : gap v u ≤ 1/R^2 := hx
  have hq : Real.sqrt (colSq (u-v)) ≤ 2/R := by
    rw [chord_sq hv hu,Real.sqrt_le_iff,div_pow]
    refine ⟨by positivity,?_⟩
    calc
      2 * gap v u ≤ 2 * (1/R^2) := by linarith
      _ ≤ _ := by rw [mul_one_div];exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply Real.log_le_log hR
  rw [le_div_iff₀ (rad_pos _ hR _),rad,mul_add,mul_one_div,div_self hR.ne']
  linarith [(le_div_iff₀' hR).mp hq]

end CLRT.DirectionUpper
