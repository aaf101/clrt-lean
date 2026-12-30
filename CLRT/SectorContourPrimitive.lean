module

public import CLRT.SectorContourDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The conic X² + Y² = 1 admits the chart u = log (Y + iX).
An entire primitive in the u coordinate compares contours without
taking limits of paths through either endpoint singularity.
-/

@[expose] public section
noncomputable section

open Complex Set
namespace CLRT.Sector.Contour

def coordX (u : ℂ) : ℂ := (cexp u - cexp (-u))/(2*I)
def coordY (u : ℂ) : ℂ := (cexp u + cexp (-u))/2
def angle (X Y : ℂ) : ℂ := log (Y + I*X)

theorem chart {X Y : ℂ} (h : X^2 + Y^2 = 1) :
    coordX (angle X Y) = X ∧ coordY (angle X Y) = Y := by
  have hp : (Y + I*X)*(Y - I*X) = 1 := by
    rw [← sq_sub_sq,mul_pow,I_sq]
    linear_combination h
  have hu : Y + I*X ≠ 0 := left_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  have hv : (Y + I*X)⁻¹ = Y - I*X := inv_eq_of_mul_eq_one_right hp
  simp only [angle,coordX,coordY,exp_neg,exp_log hu,hv]
  constructor
  · rw [div_eq_iff (by simp : (2:ℂ)*I ≠ 0)]; ring
  · ring


def weight (n : ℕ) (g : ℂ → ℂ) (z w X Y : ℂ) : ℂ :=
  cexp (-(z^2)*X^2/2) * Y^(n+2) * g (w^2*Y^2)

def Primitive (n : ℕ) (g : ℂ → ℂ) (z w : ℂ) (P : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, HasDerivAt P (-I * weight n g z w (coordX u) (coordY u)) u

theorem primitive_exists (n : ℕ) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (z w : ℂ) :
    ∃ P : ℂ → ℂ, Primitive n g z w P := by
  have h : Differentiable ℂ (fun u => -I * weight n g z w (coordX u) (coordY u)) := by
    unfold weight coordX coordY
    fun_prop
  obtain ⟨P,hP⟩ := h.isExactOn_univ
  exact ⟨P,fun u => hP u (mem_univ _)⟩

variable {n : ℕ} {g : ℂ → ℂ} {z w : ℂ} {P : ℂ → ℂ}

theorem chart_slit {X Y : ℂ} (h : X^2 + Y^2 = 1)
    (hx : X.im ≤ 0) (hy : 0 ≤ Y.re) : Y + I*X ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases h' : (Y + I*X).im = 0
  · left
    have hr : 0 ≤ (Y + I*X).re := by simp; linarith
    apply lt_of_le_of_ne hr
    intro h₀
    have he : Y + I*X = 0 := Complex.ext h₀.symm h'
    have hp : (Y + I*X)*(Y - I*X) = 1 := by
      rw [← sq_sub_sq,mul_pow,I_sq]
      linear_combination h
    exact (left_ne_zero_of_mul (hp.trans_ne one_ne_zero)) he
  · exact Or.inr h'


theorem Primitive.deriv {X Y : ℝ → ℂ} {t : ℝ} {a : ℂ}
    (hp : Primitive n g z w P)
    (h : (X t)^2 + (Y t)^2 = 1) (hs : Y t + I * X t ∈ slitPlane)
    (hx : HasDerivAt X (Y t * a) t)
    (hy : HasDerivAt Y (-(X t)*a) t) :
    HasDerivAt (fun v => P (angle (X v) (Y v))) (weight n g z w (X t) (Y t) * a) t := by
  have hu := (Complex.hasDerivAt_log hs).comp t (hy.add (hx.const_mul I))
  have he : (Y t + I*X t)⁻¹ * (-(X t)*a + I*(Y t*a)) = I*a := by
    rw [← div_eq_inv_mul, div_eq_iff (slitPlane_ne_zero hs)]
    linear_combination -(X t * a) * I_sq
  rw [he] at hu
  have hd := hp (angle (X t) (Y t))
  rw [(chart h).1,(chart h).2] at hd
  have hf : -I * weight n g z w (X t) (Y t) * (I*a) = weight n g z w (X t) (Y t) * a := by
    linear_combination -(weight n g z w (X t) (Y t) * a) * I_sq
  rw [← hf]
  exact hd.comp_of_eq t hu rfl


private theorem tangent {X Y : ℝ → ℂ} {t : ℝ}
    (h : ∀ v, (X v)^2 + (Y v)^2 = 1) (hx : DifferentiableAt ℝ X t)
    (hy : DifferentiableAt ℝ Y t) :
    X t * deriv X t + Y t * deriv Y t = 0 := by
  have hd := (hx.hasDerivAt.pow 2).add (hy.hasDerivAt.pow 2)
  have he : (fun u => (X u)^2 + (Y u)^2) = (fun _ => (1:ℂ)) := funext h
  change HasDerivAt (fun u => (X u)^2 + (Y u)^2) _ _ at hd
  rw [he] at hd
  have hv := hd.unique (hasDerivAt_const t (1:ℂ))
  norm_num at hv
  linear_combination hv/2

theorem Primitive.derivX {X Y : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hp : Primitive n g z w P) (h : ∀ u, (X u)^2 + (Y u)^2 = 1)
    (hs : Y t + I * X t ∈ slitPlane)
    (hx : HasDerivAt X v t) (hy : DifferentiableAt ℝ Y t) (hn : Y t ≠ 0) :
    HasDerivAt (fun u => P (angle (X u) (Y u))) (weight n g z w (X t) (Y t) * (v/Y t)) t := by
  apply hp.deriv (h t) hs
  · rw [mul_div_cancel₀ _ hn]
    exact hx
  · have he := tangent h hx.differentiableAt hy
    rw [hx.deriv] at he
    have hf : -(X t)*(v/Y t) = _root_.deriv Y t := by
      rw [← mul_div_assoc,div_eq_iff hn]
      linear_combination -he
    rw [hf]
    exact hy.hasDerivAt

theorem Primitive.derivY {X Y : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hp : Primitive n g z w P) (h : ∀ u, (X u)^2 + (Y u)^2 = 1)
    (hs : Y t + I * X t ∈ slitPlane)
    (hx : DifferentiableAt ℝ X t) (hy : HasDerivAt Y v t) (hn : X t ≠ 0) :
    HasDerivAt (fun u => P (angle (X u) (Y u))) (weight n g z w (X t) (Y t) * (-v/X t)) t := by
  apply hp.deriv (h t) hs
  · have he := tangent h hx hy.differentiableAt
    rw [hy.deriv] at he
    have hf : Y t*(-v/X t) = _root_.deriv X t := by
      rw [← mul_div_assoc,div_eq_iff hn]
      linear_combination -he
    rw [hf]
    exact hx.hasDerivAt
  · rw [neg_mul,mul_div_cancel₀ _ hn,neg_neg]
    exact hy

end CLRT.Sector.Contour
