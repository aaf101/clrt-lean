module
public import CLRT.AnnulusReflection
public import CLRT.AnnulusExpandBoundary
public import CLRT.ReserveStrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Link the local jets in (x,u,h,c) to the true CLRT boundary (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open Reserve
variable {B x t w : ℝ}

private theorem boundary_eq (n : ℕ) (α : ℝ) (hB : 0 < B) (x : ℝ) (hw : 0 ≤ w) :
    Expansion.boundary (Expansion.point n α B x w) =
      Y n α (B*x) ((B*x)^2*w) := by
  simp only [Expansion.boundary,Expansion.trial,Expansion.point,Expansion.x,Expansion.h,
    Expansion.u,sq_sqrt hw,Y,Rates.boundary]
  let c := knownCritical n α ((B*x)^2)
  have he : x^2+(1/B)^2*c = ((B*x)^2+c)/B^2 := by field_simp
  change c * (1 - x^2/(x^2+(1/B)^2*c)*w) = _
  rw [he,div_div_eq_mul_div,mul_comm (x^2) (B^2),←mul_pow,div_mul_eq_mul_div]

private theorem radius_eq (hB : 0 < B) (x : ℝ) (Z : Fin (n+2) → ℝ) :
    √(colSq (Pi.single 0 x + (1/B) • Z)) = strength (shifted (B*x) Z) / B := by
  have he : Pi.single 0 x + (1/B) • Z = (1/B) • shifted (B*x) Z := by
    rw [shifted,smul_add]
    congr 1
    ext i; simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split
    · field_simp
    · simp
  rw [he,colSq_smul,sqrt_mul (by positivity),sqrt_sq (by positivity),strength]
  ring

private theorem kernel_eq (f : ℝ → ℝ) (α a : ℝ) (hB : 0 < B) (hx : 0 < x) (hw : 0 ≤ w)
    (Z : Fin (n+2) → ℝ) :
    Expansion.kernel a f (Expansion.point n α B x w) Z =
      kernelL a (fun r => f (r/B)) (Y n α (B*x) ((B*x)^2*w)) ((B*x)^2*w)
        (shifted (B*x) Z) := by
  simp only [Expansion.kernel,Expansion.base,Expansion.radius,Expansion.shifted,
    boundary_eq n α hB x hw]
  simp only [Expansion.point,Expansion.x,Expansion.h,Expansion.u,radius_eq hB,kernelL,
    Pi.smul_apply,smul_eq_mul,sqrt_mul (sq_nonneg (B*x)),sqrt_sq (mul_pos hB hx).le]
  have he : shifted (B*x) Z 0 = B*x+Z 0 := by simp [shifted]
  have he' : shifted (B*x) Z 1 = Z 1 := by simp [shifted]
  rw [he,he',div_div_eq_mul_div,div_div_eq_mul_div]
  have h₁ : (x+1/B*Z 0)*B = B*x+Z 0 := by field_simp
  rw [mul_assoc _ (x+_),h₁]
  ring_nf

private theorem axis_mix (n : ℕ) (α a : ℝ) {f : ℝ → ℝ}
    (hf : RadialWeight (fun r => f (r/B))) (hB : 0 < B) (hx : 0 < x) (hw : 0 ≤ w) :
    reduced (n := n) (tilted a (fun r => f (r/B))) (B*x)
      (Y n α (B*x) ((B*x)^2*w)) ((B*x)^2*w) =
      Expansion.mix n a f (Expansion.point n α B x w) := by
  rw [(formula_L hf _ _ _ _).2,Expansion.mix]
  exact integral_congr_ae (ae_of_all _ fun Z => (kernel_eq f α a hB hx hw Z).symm)

/-- The centered boundary value used to pass from the profiles to disagreement. -/
def boundaryValue (K : Columns (n+2) → ℝ) (α t d : ℝ) :=
  reduced K t (Y n α t d) d - reduced K t (knownCritical n α (t^2)) 0

/-- The contrast in `sec:rapid`, F.2, is exactly that of the mixture in F.4.
The identity includes w = 0 and uses the finite-sample cutoff. -/
theorem boundary_L (n : ℕ) (α a : ℝ) {f : ℝ → ℝ}
    (hf : RadialWeight (fun r => f (r/B))) (hB : 0 < B) (hx : 0 < x) (hw : 0 ≤ w) :
    boundaryValue (n := n) (tilted a (fun r => f (r/B))) α (B*x) ((B*x)^2*w) =
      Expansion.A n α a f B x w := by
  have h₀ := axis_mix n α a hf hB hx (le_refl 0)
  simp only [Y,Rates.boundary,mul_zero,zero_div,sub_zero,mul_one] at h₀
  rw [boundaryValue,axis_mix n α a hf hB hx hw,h₀,Expansion.A]

end CLRT.Annulus
