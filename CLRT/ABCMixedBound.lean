module

public import CLRT.ABCBoundary
public import CLRT.ABCAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for an angular finite part in `eq:ABC`

Only the increment of J from zero enters the subtracted integral.
Keeping its exponential factor explicit allows a tighter bound
at y = 0, where the usual Gaussian envelope is too large.
-/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

variable {p v K P E a D : ℝ} {s L ω : ℂ} {w : ℕ → ℝ → ℂ}

private theorem difference {f g : ℝ → ℂ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc 0 v, ‖f x‖ ≤ K ∧ DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ K)
    (hg : ‖g 0‖ ≤ E) (hd : ∀ x ∈ Icc 0 v, ‖g x - g 0‖ ≤ x * P * E)
    (x : ℝ) (hx : x ∈ Icc 0 v) :
    ‖f x * g x - f 0 * g 0‖ ≤ K*(P+1)*E*x := by
  have hh := (convex_Icc (0:ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hf y hy).2.1.hasDerivAt.hasDerivWithinAt)
    (fun y hy => (hf y hy).2.2) (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at hh
  rw [show f x*g x - f 0*g 0 = f x*(g x-g 0) + (f x-f 0)*g 0 by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (hf x hx).1 (hd x hx) (norm_nonneg _) hK)
    (mul_le_mul hh hg (norm_nonneg _) (mul_nonneg hK hx.1))).trans_eq (by ring)


private theorem finite_uniform {f g : ℝ → ℂ} (hp : 0 < p)
    (hs : -1+p ≤ s.re) (hs' : s.re ≤ -p) (hv : v ∈ Ioc (0:ℝ) 1)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hf : ∀ x ∈ Icc 0 v, ‖f x‖ ≤ K ∧ DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ K)
    (hc : ContinuousOn g (Icc 0 v)) (hg : ‖g 0‖ ≤ E)
    (hd : ∀ x ∈ Icc 0 v, ‖g x - g 0‖ ≤ x * P * E) :
    ‖finitePart s v (fun x => f x*g x)‖ ≤ K*(P+1+v⁻¹)*E/p := by
  have hs₀ : -1 < s.re := by linarith
  have hn : p ≤ ‖s‖ := by linarith [Complex.abs_re_le_norm s,neg_le_abs s.re]
  have h₀ := hp.trans_le hn
  have hf' : ContinuousOn f (Icc 0 v) :=
    fun x hx => (hf x hx).2.1.continuousAt.continuousWithinAt
  have h := finitePart_bound hs₀ (norm_pos_iff.mp h₀) hv.1 (hf'.mul hc)
    (difference hK hf hg hd)
  refine h.trans (le_trans (b := (K*(P+1)*E)/p + (v⁻¹*(K*E))/p) ?_ (by ring_nf; exact le_rfl))
  apply add_le_add
  · exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hv.1.le hv.2 (by linarith))) hp (by linarith)
  · rw [Pi.mul_apply,norm_mul]
    have hu := Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2 hs₀.le
    rw [Real.rpow_neg_one] at hu
    have hv' := hv.1
    exact div_le_div₀ (by positivity) (mul_le_mul hu (mul_le_mul
      (hf 0 (left_mem_Icc.mpr hv'.le)).1 hg (norm_nonneg _) hK) (by positivity) (by positivity)) hp hn


/-- A bound on the angular coefficients that also controls the
subtraction at zero. -/
def AngularControl (s : ℂ) (w : ℕ → ℝ → ℂ) (D v K : ℝ) : Prop :=
  ∀ ξ ∈ Icc (0:ℝ) D, ∀ x ∈ Icc (0:ℝ) v,
    let f := fun t : ℝ => amplitude s (fun m => w m ξ) t
    ‖f x‖ ≤ K ∧ DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ K

/-- `eq:ABC`. A bound at v = 0 and a bound on increments give a
uniform estimate including the contribution of the pole. -/
theorem mixedJ_bound {q y d : ℝ} (hp : 0 < p) (hs : -1+p ≤ s.re) (hs' : s.re ≤ -p)
    (hv : v ∈ Ioc (0:ℝ) 1) (hD : D ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hω : a ≤ ω.re)
    (hK : 0 ≤ K) (hw : AngularControl s w D v K) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hg : ∀ ξ ∈ Icc (0:ℝ) D, ‖J (L-ξ) q y d 0‖ ≤ E)
    (hd : ∀ ξ ∈ Icc (0:ℝ) D, ∀ x ∈ Icc (0:ℝ) v,
      ‖J (L-ξ) q y d x - J (L-ξ) q y d 0‖ ≤ x * P * E) :
    ‖mixedJ s L ω w v D q y d‖ ≤ K*(P+1+v⁻¹)*E/p/a := by
  let g := fun ξ : ℝ =>
    finitePart s v (fun x => amplitude s (fun m => w m ξ) x * J (L-ξ) q y d x)
  have h₀ : 0 ≤ K*(P+1+v⁻¹)*E/p := by have := hv.1; positivity
  have hb (ξ : ℝ) (hξ : ξ ∈ Icc 0 D) :
      Real.exp (-0*ξ/2)*‖g ξ‖ ≤ K*(P+1+v⁻¹)*E/p := by
    rw [neg_zero,zero_mul,zero_div,Real.exp_zero,one_mul]
    exact finite_uniform (f := fun x : ℝ => amplitude s (fun m => w m ξ) x)
      (g := J (L-ξ) q y d) hp hs hs' hv hK hP hE (hw ξ hξ) (by unfold J; fun_prop)
      (hg ξ hξ) (hd ξ hξ)
  simpa only [outer,neg_zero,zero_mul,zero_div,Real.exp_zero,Complex.ofReal_one,one_mul,g,mixedJ]
    using outer_bound hD ha hω h₀ hb

end CLRT.ABC
