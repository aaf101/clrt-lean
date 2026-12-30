module

public import CLRT.VolterraKernelConv
public import CLRT.VolterraIntegralStep
public import CLRT.LaplaceLT
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution bounds on a real segment

Only the values on the positive real segment enter its convolution.
The factorial bound holds there without assumptions away from the segment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
namespace CLRT.Laplace
open Volterra

variable {d K a : ℝ} {f g : ℂ → ℂ}

private theorem sub_mem {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc 0 d) :
    (1-t)*x ∈ Icc 0 d :=
  Volterra.mul_mem ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ hx

/-- `lem:cal`. A continuous kernel has continuous convolution powers
on the same real segment. -/
theorem conv_continuous (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d)) (j : ℕ) :
    ContinuousOn (fun x : ℝ => conv f (j+1) x) (Icc 0 d) := by
  induction j with
  | zero => simpa only [Nat.zero_add,conv_one] using hc
  | succ j ih =>
    let H (x t : ℝ) := f ↑((1-t)*x) * conv f (j+1) ↑(t*x)
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => f ↑((1-p.2)*p.1)) (Icc 0 d ×ˢ Icc 0 1) :=
      hc.comp (f := fun p : ℝ × ℝ => (1-p.2)*p.1) (by fun_prop) (fun _ h => sub_mem h.2 h.1)
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => conv f (j+1) ↑(p.2*p.1)) (Icc 0 d ×ˢ Icc 0 1) :=
      ih.comp (continuous_snd.mul continuous_fst).continuousOn
        (fun _ h => Volterra.mul_mem h.2 h.1)
    have h := continuous_weighted (H := H) (ω := 1) (by simp) (h₁.mul h₂)
    simp only [sub_self,Complex.cpow_zero,one_mul,intervalIntegral.integral_of_le zero_le_one,H,
      Complex.ofReal_mul] at h
    simp only [conv_succ]
    exact Complex.continuous_ofReal.continuousOn.mul h

private theorem conv_agree (h : ∀ x ∈ Icc (0:ℝ) d, f x = g x)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) : conv f (j+1) x = conv g (j+1) x := by
  induction j generalizing x with
  | zero => simpa only [Nat.zero_add,conv_one] using h x hx
  | succ j ih =>
    rw [conv_succ,conv_succ]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    dsimp only
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,h _ (sub_mem ht' hx),
      ih _ (Volterra.mul_mem ht' hx)]

/-- `lem:cal`. Restrict the disk estimate to the real segment using
the fact that its values determine every convolution power there. -/
theorem conv_segment_bound (hK : 0 ≤ K) (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    ‖conv f (j+1) x‖ ≤ K^(j+1) * x^j / j.factorial := by
  let g (z : ℂ) : ℂ := if z.re ∈ Icc 0 d then f z.re else 0
  have h (x : ℝ) (hx : x ∈ Icc 0 d) : f x = g x := by
    simp only [g,Complex.ofReal_re,ite_eq_left hx]
  have hb (z : ℂ) (_ : z ∈ ball (0:ℂ) (d+1)) : ‖g z‖ ≤ K := by
    unfold g
    split
    · exact hf _ ‹_›
    · simpa only [norm_zero] using hK
  have hx' : (x:ℂ) ∈ ball (0:ℂ) (d+1) := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
    exact hx.2.trans_lt (lt_add_one _)
  rw [conv_agree h j x hx]
  simpa only [Complex.norm_of_nonneg hx.1] using conv_bound hK hb j _ hx'

/-- `lem:cal`. Give up the factorial in exchange for any prescribed
positive geometric base a. -/
theorem conv_geometric (hK : 0 ≤ K) (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (ha : 0 < a) (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    ‖conv f (j+1) x‖ ≤ K * Real.exp (K*d/a) * a^j := by
  refine (conv_segment_bound hK hf j x hx).trans ?_
  have h₀ := hx.1
  have hpow := Real.pow_div_factorial_le_exp (K*x/a) (by positivity) j
  have he : Real.exp (K*x/a) ≤ Real.exp (K*d/a) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hK) ha.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow.trans he) hK) (pow_nonneg ha.le j))
  rw [div_pow,div_right_comm,mul_div_assoc',div_mul_cancel₀ _ (pow_ne_zero j ha.ne'),mul_pow]
  ring

end CLRT.Laplace
