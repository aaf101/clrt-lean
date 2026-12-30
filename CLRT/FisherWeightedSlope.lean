module

public import CLRT.FisherWeightedScalar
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

variable {x x' l l' p : ℝ}

/-- Imbalance between two reflected squared weights. -/
def ratio (x x' : ℝ) := (x^2-x'^2)/(x^2+x'^2)

theorem ratio_abs (x x' : ℝ) : |ratio x x'| ≤ 1 := by
  rcases (show 0 ≤ x^2+x'^2 by positivity).eq_or_lt with h|h
  · simp [ratio,← h]
  rw [ratio,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact abs_le.mpr ⟨by linarith [sq_nonneg x],by linarith [sq_nonneg x']⟩

theorem ratio_mul (x x' : ℝ) : (x^2+x'^2)*ratio x x' = x^2-x'^2 := by
  rcases (show 0 ≤ x^2+x'^2 by positivity).eq_or_lt with h|h
  · rw [← h,zero_mul]
    linarith [sq_nonneg x,sq_nonneg x']
  exact mul_div_cancel₀ _ h.ne'

theorem ratio_sq (x x' : ℝ) : (x^2+x'^2)*ratio x x'^2 ≤ 2*(x-x')^2 := by
  rcases (show 0 ≤ x^2+x'^2 by positivity).eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ h
  rw [← mul_assoc,← sq,← mul_pow,ratio_mul]
  linarith only [sq_nonneg ((x-x')^2)]

/-- Width coefficient in the varying-weight comparison of `eq:fisher`. -/
def slope (b C t p r : ℝ) :=
  (128*t+4*C)/b^2 + 16*√C*|r| * √p

theorem slope_nonneg (b r : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    0 ≤ slope b C t p r := by unfold slope; positivity

theorem slope_dominates (hb : b ≠ 0) (hC : 0 ≤ C) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hp' : b^2*p ≤ 8*t) (r : ℝ) :
    (64*t+4*C)/b^2 * d ≤ slope b C t p r * (1+d) ∧
      16*((√(p*d))^2+√C * |r| * √(p*d)) ≤ slope b C t p r * (1+d) := by
  let A := (128*t+4*C)/b^2
  let B := 16*√C * |r| * √p
  have ha : 0 ≤ A := by unfold A; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  change _ ≤ (A+B)*(1+d) ∧ _ ≤ (A+B)*(1+d)
  constructor
  · refine mul_le_mul (le_trans ?_ (le_add_of_nonneg_right hb'))
      (by linarith) hd (add_nonneg ha hb')
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)
  · have h : 16*p ≤ A := by
      apply (le_div_iff₀ (sq_pos_of_ne_zero hb)).mpr
      linarith
    have h' : √d ≤ 1+d := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [sq_nonneg d]⟩
    have h₁ := mul_le_mul_of_nonneg_right h hd
    have h₂ := mul_le_mul_of_nonneg_left h' hb'
    rw [sq_sqrt (by positivity : 0 ≤ p*d),sqrt_mul hp]
    unfold B at *
    linarith only [h₁,h₂,ha]

private theorem ratio_lip (hp : 0 ≤ p)
    (hL : |x-x'| ≤ √(4*p)*(l+l')) :
    (x^2+x'^2)*ratio x x'^2 ≤ 16*p*(l^2+l'^2) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hL 2
  rw [sq_abs,mul_pow,sq_sqrt (by positivity : 0 ≤ 4*p)] at h₁
  linarith only [ratio_sq x x',h₁,mul_nonneg hp (sq_nonneg (l-l'))]

private theorem slope_ratio (hb : b ≠ 0) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hp' : b^2*p ≤ 8*t) (hL : |x-x'| ≤ √(4*p)*(l+l')) :
    b^4 * (x^2+x'^2) * slope b C t p (ratio x x')^2 ≤
      2*(128*t+4*C)^2*(x^2+x'^2) + 2*16^2*C*16*(8*t)^2*(l^2+l'^2) := by
  let A := (128*t+4*C)/b^2
  let B := 16*√C * |ratio x x'| * √p
  have h₁ : (A+B)^2 ≤ 2*A^2 + 2*B^2 := by linarith [sq_nonneg (A-B)]
  have h₂ : b^4*A^2 = (128*t+4*C)^2 := by unfold A; field_simp
  have h₃ : B^2 = 16^2 * C * ratio x x'^2 * p := by
    unfold B
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_sqrt hp,sq_sqrt hC]
  have h₄ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hp) hp' 2
  rw [mul_pow,← pow_mul] at h₄
  norm_num at h₄
  have h₅ := mul_le_mul_of_nonneg_left (ratio_lip hp hL)
    (show 0 ≤ b^4*2*16^2*C*p by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ 2*16^2*C*16*(l^2+l'^2) by positivity)
  refine (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ b^4 * (x^2+x'^2) by positivity)).trans ?_
  rw [h₃]
  have h₇ := congrArg (fun y : ℝ => y*(x^2+x'^2)) h₂
  linarith only [h₅,h₆,h₇]

def slopeK (C : ℝ) := 2*(1024+4*C)^2 + 2*16^2*C*16*64^2

theorem slope_lip (hb : b ≠ 0) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hp' : b^2*p ≤ 8*t) (hL : |x-x'| ≤ √(4*p)*(l+l')) :
    b^4 * (x^2+x'^2) * slope b C t p (ratio x x')^2 ≤
      slopeK C * exp (t/4) * ((x^2+l^2)+(x'^2+l'^2)) := by
  have he := add_one_le_exp (t/8)
  have hh : 1 ≤ exp (t/8) := one_le_exp_iff.mpr (by positivity)
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 128*t+4*C)
    (show 128*t+4*C ≤ (1024+4*C)*exp (t/8) by linarith [mul_le_mul_of_nonneg_left hh hC]) 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 8*t)
    (show 8*t ≤ 64*exp (t/8) by linarith) 2
  rw [mul_pow,sq (exp _),← exp_add,show t/8+t/8=t/4 by ring] at h₁
  rw [mul_pow 64,sq (exp _),← exp_add,show t/8+t/8=t/4 by ring] at h₂
  refine (slope_ratio hb hC hp hp' hL).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 2*(x^2+x'^2) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ 2*16^2*C*16*(l^2+l'^2) by positivity)
  have h₅ : 0 ≤ 2*(1024+4*C)^2*exp (t/4)*(l^2+l'^2) := by positivity
  have h₆ : 0 ≤ 2*16^2*C*16*64^2*exp (t/4)*(x^2+x'^2) := by positivity
  unfold slopeK
  linarith only [h₃,h₄,h₅,h₆]

end CLRT.Fisher

