module

public import CLRT.DirectionUpperTransfer
public import CLRT.UpperComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complex likelihood along a great circle in `sec:fisher`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper

variable {k : ℕ} {a b R H : ℝ} {v w : Fin k → ℝ}

def line (v w : Fin k → ℝ) (a : ℝ) (z : ℂ) (j : Fin k) :=
  (a:ℂ) * (Complex.cos z * v j + Complex.sin z * w j)

def analyticGain (ψ φ : Test (Columns k)) (a b : ℝ) (v w : Fin k → ℝ) (z : ℂ) :=
  complexGain ψ φ (line v w a z) (line v w b z)

theorem line_real (v w : Fin k → ℝ) (a t : ℝ) :
    line v w a t = fun j => ((a • path v w t) j:ℂ) := by
  ext j
  simp [line,path,fitColumn]

def perp (v w : Fin k → ℝ) (t : ℝ) := fitColumn v w (-Real.sin t) (Real.cos t)

theorem line_split (v w : Fin k → ℝ) (a : ℝ) (z : ℂ) (j : Fin k) :
    line v w a z j = ((a*Real.cosh z.im*path v w z.re j : ℝ):ℂ) +
      ((a*Real.sinh z.im*perp v w z.re j : ℝ):ℂ) * Complex.I := by
  unfold line path perp fitColumn
  conv_lhs => rw [← Complex.re_add_im z,Complex.cos_add,Complex.sin_add,
    Complex.cos_mul_I,Complex.sin_mul_I]
  push_cast
  ring

theorem imaginary_sq (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0)
    (a : ℝ) (z : ℂ) :
    colSq (fun i => (line v w a z i).im) = a^2 * Real.sinh z.im ^ 2 := by
  have he : (fun i => (line v w a z i).im) = (a*Real.sinh z.im) • perp v w z.re := by
    ext i
    rw [line_split,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    rfl
  rw [he,colSq_smul]
  simp [perp,fitColumn_sq,hv,hw,ho,Real.sin_sq_add_cos_sq,mul_pow]

theorem small_sinh {x : ℝ} (hx : |x| ≤ 1/2) : |Real.sinh x| ≤ 2*|x| := by
  have hh : Real.exp |x| ≤ 1+2*|x| := by
    refine (Real.exp_bound_div_one_sub_of_interval (abs_nonneg x) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
    nlinarith [abs_nonneg x]
  rw [Real.abs_sinh,Real.sinh_eq]
  linarith [Real.add_one_le_exp (-|x|),abs_nonneg x]

theorem analyticGain_entire (ψ φ : Test (Columns k)) (v w : Fin k → ℝ) (a b : ℝ) :
    Differentiable ℂ (analyticGain ψ φ a b v w) := by
  exact complexGain_entire ψ φ (by unfold line; fun_prop) (by unfold line; fun_prop)

theorem analyticGain_real (ψ φ : Test (Columns k)) (v w : Fin k → ℝ) (a b t : ℝ) :
    analyticGain ψ φ a b v w t = (gain
      (columnsLaw (a • path v w t) (b • path v w t)) ψ φ : ℂ) := by
  rw [analyticGain,line_real,line_real,complexGain_real]

/-- The unconditional Gaussian estimate suffices for the square-root
logarithmic factor in dimension two. -/
theorem circle_bound (ψ φ : Test (Columns k)) (he : a^2+b^2 = R^2) (hh : H ≤ 1/2) :
    CircleControl (fun u => gain (columnsLaw (a • u) (b • u)) ψ φ) H
      (Real.exp (2*(R*H)^2)) := by
  intro v w hv hw ho
  refine ⟨analyticGain ψ φ a b v w,analyticGain_entire ψ φ v w a b,
    analyticGain_real ψ φ v w a b,?_⟩
  intro z hz
  apply (complexGain_bound ψ φ (line v w a z) (line v w b z)).trans
  rw [imaginary_sq hv hw ho,imaginary_sq hv hw ho,← add_mul,he,Real.exp_le_exp]
  have ht := (small_sinh (hz.trans hh)).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg R)]

theorem gain_int (ψ φ : Test (Columns k)) (a b : ℝ) :
    Integrable (fun u => gain (columnsLaw (a • u) (b • u)) ψ φ) (directions k) := by
  have hi (χ : Test (Columns k)) :
      Integrable (fun v => ∫ y, χ.reject y ∂columnsLaw (a • v) (b • v)) (directions k) := by
    have h := (integrable_const (1:ℝ)).sub (FirstOrder.missAt_int χ (a,b))
    simpa only [Pi.sub_def,FirstOrder.missAt,sub_sub_cancel] using h
  exact (hi ψ).sub (hi φ)

end CLRT.DirectionUpper
