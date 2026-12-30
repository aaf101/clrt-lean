module

public import CLRT.Fisher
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

/-- Paired likelihood for the two directions reflected about the observed line.
Here r is the difference of their weights divided by their sum. -/
def blend (r X δ : ℝ) := cosh X * cosh δ + r * sinh X * sinh δ

private theorem exp_ave {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q = 1)
    (x y : ℝ) : exp (p*x+q*y) ≤ p*exp x + q*exp y :=
  convexOn_exp.2 (mem_univ x) (mem_univ y) hp hq h

theorem blend_lower (hr : |r| ≤ 1) (X δ : ℝ) : cosh (X+r*δ) ≤ blend r X δ := by
  let p := (1+r)/2
  let q := (1-r)/2
  have hp : 0 ≤ p := by unfold p;linarith [(abs_le.mp hr).1]
  have hq : 0 ≤ q := by unfold q;linarith [(abs_le.mp hr).2]
  have hh : p+q=1 := by unfold p q;ring
  have h₁ := exp_ave hp hq hh (X+δ) (X-δ)
  have h₂ := exp_ave hp hq hh (-(X+δ)) (-(X-δ))
  rw [show p*(X+δ)+q*(X-δ)=X+r*δ by unfold p q;ring] at h₁
  rw [show p*(-(X+δ))+q*(-(X-δ))=-(X+r*δ) by unfold p q;ring] at h₂
  have he : blend r X δ = p*cosh (X+δ) + q*cosh (X-δ) := by
    rw [blend,cosh_add,cosh_sub]
    unfold p q
    ring
  rw [he,cosh_eq,cosh_eq,cosh_eq]
  linarith only [h₁,h₂]

private theorem sinh_le (x : ℝ) : |sinh x| ≤ |x| * exp |x| := by
  rw [abs_sinh,sinh_eq]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*|x|))) (exp_pos |x|).le
  rw [← exp_add,show -(2*|x|) + |x| = -|x| by ring] at h
  linarith

private theorem cosh_le (x : ℝ) : cosh x ≤ exp |x| := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self x),exp_le_exp.mpr (neg_le_abs x)]

theorem blend_difference (r X δ : ℝ) :
    blend r X δ - cosh X ≤ (δ^2/2+|r| * |X| * |δ|)*exp (|X|+|δ|) := by
  have h₀ := mul_le_mul_of_nonneg_left (ABC.cosh_upper_sq δ) (cosh_pos X).le
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul (cosh_le X) (cosh_le δ) (cosh_pos _).le (exp_pos _).le)
    (show 0 ≤ δ^2/2 by positivity)
  have h₂ : r*sinh X*sinh δ ≤ |r| * (|X| * exp |X|) * (|δ| * exp |δ|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sinh_le X) (abs_nonneg _))
      (sinh_le δ) (abs_nonneg _) (by positivity)
  rw [blend,exp_add]
  linarith only [h₀,h₁,h₂]

theorem cosh_square_gap (x y : ℝ) (h : |y| ≤ |x|) :
    (x^2-y^2)/2 ≤ cosh x - cosh y := by
  rw [← cosh_abs x,← cosh_abs y]
  let u := (|x|+|y|)/2
  let w := (|x|-|y|)/2
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : 0 ≤ w := by unfold w; linarith
  have hs := mul_le_mul (self_le_sinh_iff.mpr hu) (self_le_sinh_iff.mpr hw)
    hw (hu.trans (self_le_sinh_iff.mpr hu))
  have h₃ := cosh_add u w
  have h₄ := cosh_sub u w
  rw [show u+w=|x| by unfold u w; ring] at h₃
  rw [show u-w=|y| by unfold u w; ring] at h₄
  have h₅ : (x^2-y^2)/2=2*(u*w) := by
    unfold u w
    rw [← sq_abs x,← sq_abs y]
    ring
  linarith only [h₃,h₄,h₅,hs]

theorem cosh_square_upper (x y : ℝ) (h : |y| ≤ |x|) :
    cosh x - cosh y ≤ (x^2-y^2)/2 * exp |x| := by
  let u := (|x|+|y|)/2
  let w := (|x|-|y|)/2
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : 0 ≤ w := by unfold w; linarith
  have hs : sinh u * sinh w ≤ (u*exp u)*(w*exp w) := by
    have h₁ := sinh_le u
    have h₂ := sinh_le w
    rw [abs_of_nonneg hu] at h₁
    rw [abs_of_nonneg hw] at h₂
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have he : u+w=|x| := by unfold u w; ring
  have h₃ := cosh_add u w
  have h₄ := cosh_sub u w
  rw [he,cosh_abs] at h₃
  rw [show u-w=|y| by unfold u w; ring,cosh_abs] at h₄
  have h₅ : (x^2-y^2)/2=2*(u*w) := by
    unfold u w
    rw [← sq_abs x,← sq_abs y]
    ring
  rw [h₅,← he,exp_add]
  linarith only [h₃,h₄,hs]

theorem cap_bound (hC : 0 ≤ C) (hd : 0 ≤ d) (hX : |X| ≤ |a| * √C) (hδ : δ^2 ≤ a^2*d/128) :
    exp (|X|+|δ|) ≤ cap a C d := by
  have h₁ := sq_nonneg (|a|-8*√C)
  rw [sub_sq,sq_abs,mul_pow,sq_sqrt hC] at h₁
  have h₂ : |δ| ≤ a^2/16+d/32 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (2*a^2-d)]
  exact exp_le_exp.mpr (by linarith)

end CLRT.Fisher

