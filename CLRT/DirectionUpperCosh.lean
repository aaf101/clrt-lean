module

public import CLRT.DirectionUpperPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute bounds on the centered hyperbolic cosine in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper FirstOrder

variable {k : ℕ} {v w : Fin k → ℝ}

private theorem angle_exp (x y : ℝ) :
    ‖Complex.exp ((x:ℂ) + (y:ℂ)*Complex.I) - (Real.exp x:ℂ)‖ ≤
      2 * min 1 |y| * Real.exp x := by
  rw [Complex.exp_add,← Complex.ofReal_exp,mul_comm _ (Complex.exp _),
    ← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total |y| 1 with hy|hy
  · rw [min_eq_right hy]
    simpa using Complex.norm_exp_sub_one_le (show ‖(y:ℂ) * Complex.I‖ ≤ 1 by simpa)
  · rw [min_eq_left hy]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_mul_I]
    simp
    norm_num


private theorem angle_cosh (x y : ℝ) :
    ‖Complex.cosh ((x:ℂ) + (y:ℂ)*Complex.I) - (Real.cosh x:ℂ)‖ ≤
      2 * min 1 |y| * Real.cosh x := by
  have he :
      Complex.cosh ((x:ℂ) + (y:ℂ)*Complex.I) - (Real.cosh x:ℂ) =
      ((Complex.exp ((x:ℂ) + (y:ℂ)*Complex.I) - (Real.exp x:ℂ)) +
       (Complex.exp (((-x:ℝ):ℂ) + ((-y:ℝ):ℂ)*Complex.I) - (Real.exp (-x):ℂ))) / 2 := by
    rw [Complex.cosh,Real.cosh_eq]
    push_cast
    rw [neg_add,neg_mul]
    ring
  rw [he,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add (angle_exp x y) (angle_exp (-x) (-y))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_neg,Real.cosh_eq]
  exact le_of_eq (by ring)


private theorem subtract_cosh (x y z : ℝ) :
    ‖Complex.cosh ((x:ℂ) + (y:ℂ)*Complex.I) - (Real.cosh z:ℂ)‖ ≤
      3 * |Real.cosh x - Real.cosh z| + 2 * |y| * Real.cosh z := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.cosh x:ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add_left (angle_cosh x y) _).trans ?_
  have hm : 0 ≤ min 1 |y| := le_min zero_le_one (abs_nonneg _)
  have he := mul_le_mul_of_nonneg_left
    (le_abs_self (Real.cosh x - Real.cosh z)) hm
  have hl := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) |y|)
    (abs_nonneg (Real.cosh x - Real.cosh z))
  have hu := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) |y|) (Real.cosh_pos z).le
  linarith only [he,hl,hu]


private theorem scaled_cosh (s c : ℝ) :
    Real.exp (-(s^2)/2) * |s| * Real.cosh (s*c) ≤ Real.exp ((1+|c|)^2/2) := by
  have h₁ : |s| ≤ Real.exp |s| := by linarith [Real.add_one_le_exp |s|]
  have h₂ : Real.cosh (s*c) ≤ Real.exp |s*c| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self (s*c)),
      Real.exp_le_exp.mpr (neg_le_abs (s*c))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le) h₂
    (Real.cosh_pos _).le (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,abs_mul,Real.exp_le_exp]
  linarith [sq_nonneg (|s| - (1+|c|)),sq_abs s]


private theorem ortho (hv : colSq v = 1) (hw : colSq w = 1)
    (ho : colDot v w = 0) (x : ℝ) :
    colSq (perp v w x) = 1 ∧ colDot (path v w x) (perp v w x) = 0 := by
  refine ⟨by simp [perp,fitColumn_sq,hv,hw,ho,Real.sin_sq_add_cos_sq],?_⟩
  calc
    _ = Real.cos x * (-Real.sin x) * colSq v + Real.sin x * Real.cos x * colSq w +
        (Real.cos x ^ 2 - Real.sin x ^ 2) * colDot v w := by
      simp only [colSq,colDot,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold perp path fitColumn; ring
    _ = _ := by rw [hv,hw,ho]; ring

private theorem perp_dot (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0)
    (S : Fin k → ℝ) : |colDot w S| ≤ 1 + Real.sqrt (Oracle.perp v S) := by
  refine le_trans (b := Real.sqrt (Oracle.perp v S)) ?_ (by linarith)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simpa [Fisher.cross,Oracle.perp,hw,ho] using Fisher.cross_sq v w S hv


private theorem perturb (a y c u h W : ℝ) (hu : |u| ≤ W) (hh : 0 ≤ h) :
    let s := a * Real.cosh y
    h * Real.exp (-(s^2)/2) * (2*|a*Real.sinh y*u| * Real.cosh (s*c)) ≤
      2 * Real.exp ((1+|c|)^2/2) * |Real.sinh y| * (h*W) := by
  intro s
  have hW := (abs_nonneg _).trans hu
  have ha : |a| ≤ |s| := by
    rw [show s = a * Real.cosh y from rfl,abs_mul,abs_of_pos (Real.cosh_pos _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh y)
  calc
    _ = 2 * (Real.exp (-(s^2)/2) * |a| * Real.cosh (s*c)) * |Real.sinh y| * (h*|u|) := by
      rw [abs_mul,abs_mul]; ring
    _ ≤ _ := by
      have ht := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
        (Real.exp_pos (-(s^2)/2)).le) (Real.cosh_pos (s*c)).le).trans (scaled_cosh s c)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
        (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)) (mul_le_mul_of_nonneg_left hu hh)
          (by positivity) (by positivity)


/-- `eq:complex`. A single bound using the two expected absolute
discrepancies, with no restriction on the size of the first mean. -/
theorem centered_bound (ψ φ : Test (Columns k)) (hv : colSq v = 1) (hw : colSq w = 1)
    (ho : colDot v w = 0) (a b x y c : ℝ) (p : Columns k) :
    let V := path v w x
    let W := perp v w x
    let s := a * Real.cosh y
    ‖centeredKernel ψ φ V W a b y c p‖ ≤ Real.exp ((a^2+b^2)*(Real.sinh y)^2/2) *
      (3 * cost ψ φ V c |s| p +
       2 * Real.exp ((1+|c|)^2/2) * |Real.sinh y| * perpCost ψ φ V p) := by
  intro V W s
  let h := |ψ.reject p - φ.reject p|
  have hp : |colDot W p.1| ≤ 1 + Real.sqrt (Oracle.perp V p.1) :=
    perp_dot (path_unit hv hw ho x) (ortho hv hw ho x).1 (ortho hv hw ho x).2 _
  have he : ‖prefactor ψ φ W a b y p‖ =
      Real.exp ((a^2+b^2)*(Real.sinh y)^2/2) * (h * Real.exp (-(s^2)/2)) := by
    rw [norm_prefactor,mul_left_comm _ h,mul_assoc,← Real.exp_add,← Real.exp_add]
    unfold h
    congr 2
    unfold s
    rw [mul_pow,mul_pow]
    linarith only [congrArg (fun z => a^2*z) (Real.cosh_sq_sub_sinh_sq y)]
  rw [centeredKernel,norm_mul,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left
    (subtract_cosh (s*colDot V p.1) (a*Real.sinh y*colDot W p.1) (s*c))
    (show 0 ≤ h * Real.exp (-(s^2)/2) by unfold h; positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (perturb a y c _ h _ hp (abs_nonneg _))
  unfold cost
  rw [sq_abs]
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    unfold h
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos hs,neg_mul,neg_mul,Real.cosh_neg,Real.cosh_neg]
    unfold h
    exact le_of_eq (by ring)

end CLRT.DirectionUpper
