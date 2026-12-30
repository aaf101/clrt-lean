module

public import CLRT.SingularitySeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}


/-- A uniform geometric bound on the Taylor remainder, including
the cases of orders one, two and three used at the saddle. -/
theorem remainder (hr : 0 < r) (hM : 0 < M)
    (h : AnalyticOnNhd ℂ f (closedBall z r))
    (hc : ∀ y ∈ closedBall z r, ‖f y‖ ≤ M)
    (hw : ‖w-z‖ ≤ r/2) (n : ℕ) :
    ‖f w - ∑ i ∈ Finset.range n, coeff f z i * (w-z)^i‖ ≤
      (2*M/r^n) * ‖w-z‖^n := by
  have hb : w ∈ ball z r := by rw [mem_ball,dist_eq_norm]; linarith
  have hh := (hasSum_nat_add_iff' n).mpr (coeff_series h hb)
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (M/r^n*‖w-z‖^n)
  refine (hh.norm_le_of_bounded hg fun i => ?_).trans_eq (by ring)
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (coeff_bound hr h hc _) (by positivity)).trans ?_
  calc
    _ = M/r^n * ‖w-z‖^n * (‖w-z‖/r)^i := by
      rw [pow_add,pow_add,div_pow]
      ring
    _ ≤ _ := by
      have h0 : ‖w-z‖/r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h0 i) (by positivity)

def unit (θ : ℝ) := Complex.exp ((θ:ℂ)*Complex.I)

theorem unit_norm (θ : ℝ) : ‖unit θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem unit_distance (θ : ℝ) : ‖unit θ-1‖^2 = 2*(1-Real.cos θ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,unit,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem unit_distance_le (θ : ℝ) : ‖unit θ-1‖ ≤ |θ| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),unit_distance,sq_abs]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := θ)]

theorem unit_second (hθ : |θ| ≤ 1) :
    ‖unit θ-1-(θ:ℂ)*Complex.I‖ ≤ |θ|^2 := by
  have he : ‖(θ:ℂ)*Complex.I‖ = |θ| := by simp
  simpa only [unit,he] using Complex.norm_exp_sub_one_sub_id_le (he.trans_le hθ)

theorem unit_third (hθ : |θ| ≤ 1) :
    ‖unit θ-1-(θ:ℂ)*Complex.I+(θ:ℂ)^2/2‖ ≤ |θ|^3 := by
  have he : ‖(θ:ℂ)*Complex.I‖ = |θ| := by simp
  have hh := Complex.exp_bound (he.trans_le hθ) (n := 3) (by decide)
  rw [he] at hh
  refine (show unit θ-1-(θ:ℂ)*Complex.I+(θ:ℂ)^2/2 =
    unit θ - ∑ m ∈ Finset.range 3, ((θ:ℂ)*Complex.I)^m/(m.factorial:ℂ) by
      norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq];ring) ▸ ?_
  exact hh.trans (by norm_num [Nat.factorial]; linarith [pow_nonneg (abs_nonneg θ) 3])

theorem unit_square (hθ : |θ| ≤ 1) : ‖(unit θ-1)^2 + (θ:ℂ)^2‖ ≤ 2*|θ|^3 := by
  have he : (unit θ-1)^2 + (θ:ℂ)^2 =
      (unit θ-1-(θ:ℂ)*Complex.I)*(unit θ-1+(θ:ℂ)*Complex.I) := by
    rw [mul_comm (unit θ-1-_) _,← sq_sub_sq,mul_pow,Complex.I_sq]
    ring
  rw [he,norm_mul]
  have hh := (norm_add_le (unit θ-1) ((θ:ℂ)*Complex.I)).trans
    (add_le_add (unit_distance_le θ) (show ‖(θ:ℂ)*Complex.I‖ ≤ |θ| by simp))
  exact (mul_le_mul (unit_second hθ) hh (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The elementary trigonometric inequality in `lem:singularity`. -/
theorem frequency (j : ℕ) (θ : ℝ) :
    1 - Real.cos (j*θ) ≤ (j:ℝ)^2 * (1-Real.cos θ) := by
  have hu : ‖unit θ^j-1‖ ≤ (j:ℝ)*‖unit θ-1‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show unit θ^(j+1)-1 = (unit θ^j-1)*unit θ+(unit θ-1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,unit_norm,mul_one,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_left ih _
  have he : unit (j*θ) = unit θ^j := by
    rw [unit,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]
    rfl
  rw [← he] at hu
  have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [unit_distance,mul_pow,unit_distance] at hh
  linarith

end CLRT.Saddle

