module

public import CLRT.PolarChangeWindow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {M z x s r R w X Z : ℝ}

private theorem sinh_mul_exp (x : ℝ) : sinh x ≤ x*exp x := by
  rw [sinh_eq]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*x))) (exp_pos x).le
  rw [← exp_add,show -(2*x) + x = -x by ring] at h
  linarith only [h]

private theorem sinh_grow (ha : 0 ≤ a) (hz : 0 < z) (hr : 0 ≤ r) (hr' : r ≤ R) :
    sinh (a * (z+r)) ≤ ((1+R/z) * sinh (a*z)) * exp (a*r) := by
  have h : exp (-(a*z)) ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have he : sinh (a*(z+r)) = sinh (a*z) * exp (a*r) + exp (-(a*z)) * sinh (a*r) := by
    rw [mul_add,sinh_add,← cosh_sub_sinh,← cosh_add_sinh]
    ring
  have hg := mul_le_of_le_one_left (sinh_nonneg_iff.mpr (by positivity : 0 ≤ a*r)) h
  have hf : a*r ≤ R/z * sinh (a*z) := by
    calc
      a*r ≤ a*R := mul_le_mul_of_nonneg_left hr' ha
      _ = R/z * (a*z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr (by positivity))
        (div_nonneg (hr.trans hr') hz.le)
  rw [he]
  linarith only [hg,sinh_mul_exp (a*r),
    mul_le_mul_of_nonneg_right hf (exp_pos (a*r)).le]

private theorem cosh_loc (hX : |X| ≤ M) (hZ : |Z| ≤ M) :
    |cosh X - cosh Z| ≤ sinh M * |X-Z| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y (_ : y ∈ Icc (-M) M) => (hasDerivAt_cosh y).hasDerivWithinAt)
    (fun y hy => by rw [norm_eq_abs,abs_sinh]; exact sinh_le_sinh.mpr (abs_le.mpr hy))
    (convex_Icc _ _) (abs_le.mp hZ) (abs_le.mp hX)
  simpa only [norm_eq_abs] using h

theorem local_cosh (ha : 0 ≤ a) (hz : 0 < z) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hX : |X| ≤ z+r) (hZ : |Z| ≤ z+r) (hXZ : |X-Z| ≤ w) :
    |cosh (a*X) - cosh (a*Z)| ≤ ((1+R/z) * (a * sinh (a*z))) * exp (a*r) * w := by
  have hh (x : ℝ) (hx : |x| ≤ z+r) : |a*x| ≤ a*(z+r) := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hx ha
  refine (cosh_loc (hh _ hX) (hh _ hZ)).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul (sinh_grow ha hz hr hr')
    (mul_le_mul_of_nonneg_left hXZ ha) (by positivity)
      (by have := hr.trans hr'; have := sinh_nonneg_iff.mpr (by positivity : 0 ≤ a*z); positivity)
    ).trans_eq (by ring)

theorem crude_cosh (ha : 0 ≤ a) (hX : |X| ≤ R) :
    |cosh (a*X) - 1| ≤ R^2*a^2 * exp (R*a) := by
  have h : |a*X| ≤ R*a := by
    rw [abs_mul,abs_of_nonneg ha,mul_comm R]
    exact mul_le_mul_of_nonneg_left hX ha
  have h' := (abs_nonneg _).trans h
  have hh := cosh_loc h (by rw [abs_zero];exact h' : |(0:ℝ)| ≤ R*a)
  rw [cosh_zero,sub_zero] at hh
  exact hh.trans ((mul_le_mul (sinh_mul_exp (R*a)) h (abs_nonneg _) (by positivity)).trans_eq
    (by ring))

def margin (M : ℝ) := M*M + M + 2

theorem margin_pos (hM : 2 ≤ M) : 0 < margin M := by
  unfold margin
  nlinarith

theorem project_range (hM : 2 ≤ M) (ht : 2 ≤ t)
    (hd : d ∈ Icc (1:ℝ) 2) (hx : |x| ≤ 1) (hw : |w| ≤ s)
    (hY : |sqrt Y - z| ≤ M/t) (hδ : |δ| ≤ M/t)
    (h : |sqrt y - sqrt Y| ≤ M*|δ|) :
    let r := margin M * (s + 1/t)
    |sqrt y * x + sqrt d * w| ≤ z+r ∧
    |sqrt Y * x + sqrt d * w| ≤ z+r ∧
    |(sqrt y * x + sqrt d * w) - (sqrt Y * x + sqrt d * w)| ≤ M*|δ| := by
  intro r
  have hM' : 0 ≤ M := by linarith
  have ht' : 0 < t := by linarith
  have hs := (abs_nonneg _).trans hw
  have hm : 2 ≤ margin M := by unfold margin; nlinarith
  have hr : M*(M/t) + M/t + 2*s ≤ r := by
    calc
      _ ≤ M*(M/t) + M/t + margin M*s + 2/t := by
        linarith only [mul_le_mul_of_nonneg_right hm hs,
          show 0 ≤ 2/t by positivity]
      _ = r := by unfold r margin; ring
  have hub : |sqrt d * w| ≤ 2*s := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hd.2]⟩)
      hw (abs_nonneg _) (by norm_num)
  have hxb (u : ℝ) : |sqrt u * x + sqrt d * w| ≤ sqrt u + 2*s := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hub)
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) hx
  refine ⟨(hxb _).trans ?_,(hxb _).trans ?_,?_⟩
  · linarith only [hr,(abs_le.mp hY).2,(abs_le.mp h).2,
      mul_le_mul_of_nonneg_left hδ hM']
  · linarith only [hr,(abs_le.mp hY).2,show 0 ≤ M*(M/t) by positivity]
  · rw [add_sub_add_right_eq_sub,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans h

end CLRT.Favor

