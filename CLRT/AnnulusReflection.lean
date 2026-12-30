module
public import CLRT.AnnulusOrbit
public import CLRT.FisherWeightedCosh
import all CLRT.AnnulusWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Reflection of the second coordinate in the mixtures of Appendix F. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open Metric
variable {f : ℝ → ℝ} {a t y d : ℝ}

def shifted (t : ℝ) (Z : Fin (n+2) → ℝ) := Pi.single 0 t + Z

def slice (K : Columns (n+2) → ℝ) (t y d : ℝ) (Z : Fin (n+2) → ℝ) :=
  K (plane n √y √d,shifted t Z)

def sliced (K : Columns (n+2) → ℝ) := ∀ S : Fin (n+2) → ℝ, ∃ C : ℝ, ∀ v, ‖K (S,v)‖ ≤ C

variable {K : Columns (n+2) → ℝ}

private theorem slice_int (hm : SymmetricKernel K) (hs : sliced K) (S : Fin (n+2) → ℝ)
    (t : ℝ) : Integrable (fun Z => K (S,shifted t Z)) (gaussian 0) := by
  obtain ⟨C,hC⟩ := hs S
  exact Integrable.of_bound (hm.meas.comp (measurable_const.prodMk
    (measurable_const.add measurable_id))).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)


theorem tilted_sliced (a : ℝ) (hf : RadialWeight f) : sliced (tilted (k := n+2) a f) := by
  obtain ⟨C,hC⟩ := hf.bound
  intro S
  refine ⟨C*(exp (a^2)*exp (colSq S/4)),fun v => ?_⟩
  have hv : 0 ≤ strength v := sqrt_nonneg _
  rw [tilted,norm_mul,Real.norm_of_nonneg (hf.nonneg _ hv)]
  exact mul_le_mul (hC _ hv) (ratio_majorant a v S) (norm_nonneg _)
    ((hf.nonneg _ hv).trans (hC _ hv))

theorem quadratic_sliced (hf : RadialWeight f) : sliced (quadratic (k := n+2) f) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨R,hR⟩ := hf.support
  intro S
  have hc := (hf.nonneg 0 le_rfl).trans (hC _ le_rfl)
  have hS : 0 ≤ colSq S := by rw [←strength_sq]; positivity
  refine ⟨C * (R^2*(colSq S+1)),fun v => ?_⟩
  have hv : 0 ≤ strength v := sqrt_nonneg _
  rw [quadratic,norm_mul,Real.norm_of_nonneg (hf.nonneg _ hv)]
  rcases le_or_gt (strength v) R with hr|hr
  · apply mul_le_mul (hC _ hv) _ (norm_nonneg _) hc
    have h : colDot v S ^ 2 ≤ colSq v * colSq S :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v S
    have h₁ : colSq v ≤ R^2 := by rw [←strength_sq]; exact pow_le_pow_left₀ hv hr _
    have h₂ : 0 ≤ colSq v := by rw [←strength_sq]; positivity
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (colDot v S)]
  · rw [hR _ hr,zero_mul]; positivity

private theorem reflected (hm : SymmetricKernel K) (hs : sliced K) (t y d : ℝ) :
    let P := fun b Z => K (plane n √y b,shifted t Z)
    Integrable (fun Z => (P √d Z + P (-√d) Z)/2) (gaussian 0) ∧
    reduced K t y d = ∫ Z, (P √d Z + P (-√d) Z)/2 ∂gaussian 0 := by
  intro P
  have h₁ : Integrable (P √d) (gaussian 0) := slice_int hm hs _ _
  have h₂ : Integrable (P (-√d)) (gaussian 0) := slice_int hm hs _ _
  have he : (∫ Z, P √d Z ∂gaussian 0) = ∫ Z, P (-√d) Z ∂gaussian 0 :=
    same_gram (S := plane n √y √d) (U := plane n √y (-√d))
      (T := Pi.single 0 t) (V := Pi.single 0 t) hm (by rw [plane_sq,plane_sq,neg_sq]) rfl (by simp [plane_dot])
  refine ⟨(h₁.add h₂).div_const _,?_⟩
  change (∫ Z, P √d Z ∂gaussian 0) = _
  rw [integral_div,integral_add h₁ h₂,←he]
  ring

def kernelL (a : ℝ) (f : ℝ → ℝ) (y d : ℝ) (V : Fin (n+2) → ℝ) :=
  exp (-a^2/2) * f (strength V) *
    cosh (a * √y * V 0 / strength V) * cosh (a * √d * V 1 / strength V)

def kernelQ (f : ℝ → ℝ) (y d : ℝ) (V : Fin (n+2) → ℝ) :=
  f (strength V) * (V 0^2*y + V 1^2*d - colSq V)

private theorem L_identity (a y d : ℝ) (V : Fin (n+2) → ℝ) :
    (tilted a f (plane n √y √d,V) + tilted a f (plane n √y (-√d),V)) / 2 =
      kernelL a f y d V := by
  have h (b : ℝ) : a * colDot (direction V) (plane n √y b) =
      a * √y * V 0 / strength V + a * b * V 1 / strength V := by
    rw [plane_dot]
    simp only [strength,direction,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  simp only [tilted,Scalar.ratio,kernelL,h,mul_neg,neg_mul,neg_div]
  rw [←sub_eq_add_neg,cosh_add,cosh_sub]
  ring

theorem formula_L (hf : RadialWeight f) (a t y d : ℝ) :
    Integrable (fun Z : Fin (n+2) → ℝ => kernelL a f y d (shifted t Z)) (gaussian 0) ∧
    reduced (n := n) (tilted a f) t y d =
      ∫ Z : Fin (n+2) → ℝ, kernelL a f y d (shifted t Z) ∂gaussian 0 := by
  simpa only [L_identity] using
    reflected (n := n) (tilted_symmetric hf.meas a) (tilted_sliced a hf) t y d

theorem formula_Q (hf : RadialWeight f) (t : ℝ) (hy : 0 ≤ y) (hd : 0 ≤ d) :
    Integrable (fun Z : Fin (n+2) → ℝ => kernelQ f y d (shifted t Z)) (gaussian 0) ∧
    reduced (n := n) (quadratic f) t y d =
      ∫ Z : Fin (n+2) → ℝ, kernelQ f y d (shifted t Z) ∂gaussian 0 := by
  have he (V : Fin (n+2) → ℝ) :
      (quadratic f (plane n √y √d,V) + quadratic f (plane n √y (-√d),V)) / 2 =
        kernelQ f y d V := by
    simp only [quadratic,plane_dot,kernelQ]
    linear_combination (f (strength V) * V 0^2) * (sq_sqrt hy) +
      (f (strength V) * V 1^2) * (sq_sqrt hd)
  simpa only [he] using
    reflected (n := n) (quadratic_symmetric hf.meas) (quadratic_sliced hf) t y d

end CLRT.Annulus
