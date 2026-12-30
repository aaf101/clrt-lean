module
public import CLRT.PosteriorReplaceMoments
import all CLRT.FisherWeightedCosh
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing long chords in the weighted posterior comparison, Appendix G. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u T : Fin k → ℝ} {b t δ : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {S : Fin k → ℝ} {a M : ℝ}

private theorem exp_remainder {x y K : ℝ} (hx : x ≤ K) (hy : y ≤ K) :
    exp x - exp y - exp y * (x-y) ∈ Icc (0:ℝ) ((x-y)^2 * exp K) := by
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show y+(x-y)=x by ring] at hl
  rw [← exp_add,show x+(y-x)=y by ring] at hu
  refine ⟨by linarith only [hl],?_⟩
  rcases le_total y x with h|h
  · have hr : exp x - exp y ≤ exp K * (x-y) := by
      linarith only [hu,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (sub_nonneg.mpr h)]
    linarith only [hu,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]
  have hr : exp y - exp x ≤ exp K * (y-x) := by
    linarith only [hl,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (sub_nonneg.mpr h)]
  linarith only [hu,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h)]

theorem cosh_remainder {x y K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    cosh x - cosh y - sinh y * (x-y) ∈ Icc (0:ℝ) ((x-y)^2 * exp K) := by
  have h₁ := exp_remainder ((le_abs_self _).trans hx) ((le_abs_self _).trans hy)
  have h₂ := exp_remainder ((neg_le_abs _).trans hx) ((neg_le_abs _).trans hy)
  rw [cosh_eq,cosh_eq,sinh_eq]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem tangential_sq (hn : colSq n = 1) (x : Fin k → ℝ) :
    colSq (tangential n x) = colSq x - (colDot n x)^2 := by
  rw [← dot_self,tangential,dot_add,dot_flip,dot_add,dot_self,dot_flip x n,
    dot_flip (x+_),dot_add,dot_self,hn]
  ring

theorem chord_sq (hn : colSq n = 1) (x : Fin k → ℝ) :
    chordSq n x = colSq (tangential n x) + (colDot n x - 1)^2 := by
  rw [chordSq,← dot_self,show x-n = x + (-1:ℝ) • n by simp [sub_eq_add_neg],
    dot_add,dot_flip,dot_add,dot_self,dot_flip x n,dot_flip (x+_),dot_add,dot_self,hn,
    tangential_sq hn]
  ring

theorem dot_split (hn : colSq n = 1) (x S : Fin k → ℝ) :
    colDot x S = colDot n x * colDot n S + colDot (tangential n x) (tangential n S) := by
  unfold tangential
  rw [dot_add,dot_flip (x+_) S,dot_add,dot_flip (x+_) n,dot_add,dot_self,hn,dot_flip S n,dot_flip S x]
  ring

theorem dot_cap (hn : colSq n = 1) (hu : colSq u = 1) (hr : |colDot n S| ≤ M)
    (hc : strength (u-n) ≤ δ) :
    |colDot u S| ≤ M + δ * strength (tangential n S) := by
  rw [dot_split hn]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hx : strength (tangential n u) ≤ strength (u-n) := by
    apply Real.sqrt_le_sqrt
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (chord_sq hn u).symm
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (dot_abs hn hu)).trans hr)
    ((cs _ _).trans (mul_le_mul_of_nonneg_right (hx.trans hc) (sqrt_nonneg _)))

theorem second_nonneg (μ : Measure (Fin k → ℝ)) (n : Fin k → ℝ) :
    0 ≤ second μ n := integral_nonneg fun u => by unfold chordSq colSq; positivity

theorem mean_displacement (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (hr : |colDot n S| ≤ M) :
    |colDot (meanDir μ) S - colDot n S| ≤
      second μ n / 2 * M + tang μ n * strength (tangential n S) := by
  have he : colDot (meanDir μ) S - colDot n S =
      (colDot n (meanDir μ) - 1) * colDot n S +
        colDot (tangential n (meanDir μ)) (tangential n S) := by rw [dot_split hn];ring
  rw [he,radial hn hu]
  apply (abs_add_le _ _).trans
  rw [abs_mul,neg_div,abs_neg,abs_of_nonneg (div_nonneg (second_nonneg μ n) (by norm_num : (0:ℝ) ≤ 2))]
  exact add_le_add (mul_le_mul_of_nonneg_left hr (div_nonneg (second_nonneg μ n) (by norm_num : (0:ℝ) ≤ 2))) (cs _ _)

theorem dot_error_sq (hn : colSq n = 1) (hr : |colDot n S| ≤ M) (u : Fin k → ℝ) :
    (colDot u S - colDot n S)^2 ≤
      (M^2 + strength (tangential n S)^2) * chordSq n u := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (cs (u-n) S) 2
  have he : colDot (u-n) S = colDot u S - colDot n S := by
    simp [colDot,sub_mul,Finset.sum_sub_distrib]
  rw [he,sq_abs,mul_pow,strength_sq,strength_sq,mul_comm] at h
  apply h.trans
  rw [chordSq,strength_sq,tangential_sq hn]
  apply mul_le_mul_of_nonneg_right _ (by unfold colSq; positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hh
  linarith

end CLRT.Fisher.Posterior

