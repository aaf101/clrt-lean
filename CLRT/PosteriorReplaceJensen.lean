module
public import CLRT.PosteriorReplaceBound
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

variable {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {S : Fin k → ℝ} {a z M : ℝ}

theorem jensen (hu : ∀ᵐ u ∂μ, colSq u = 1) (a : ℝ) (S : Fin k → ℝ) :
    cosh (a*colDot (meanDir μ) S) ≤ H μ a S := by
  let y := a*colDot (meanDir μ) S
  have hi : Integrable (fun u => colDot u S) μ :=
    (unit_dot_int hu S).congr (ae_of_all _ fun _ => dot_flip _ _)
  have he : (∫ u, colDot u S ∂μ) = colDot (meanDir μ) S := by
    rw [dot_flip,dot_mean hu S]
    exact integral_congr_ae (ae_of_all _ fun _ => dot_flip _ _)
  have hj : Integrable (fun u => sinh y*(a*colDot u S-y)) μ :=
    ((hi.const_mul a).sub (integrable_const y)).const_mul (sinh y)
  have hq : (∫ u, cosh y + sinh y * (a * colDot u S - y) ∂μ) ≤ H μ a S := by
    refine integral_mono ((integrable_const _).add hj) (cosh_int hu a S) fun u => ?_
    have hl := (cosh_remainder (le_max_left |a * colDot u S| |y|) (le_max_right _ _)).1
    linarith only [hl]
  rw [integral_add (integrable_const _) hj,integral_const_mul,
    integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,he,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,
    show a*colDot (meanDir μ) S = y from rfl,sub_self,mul_zero,add_zero] at hq
  exact hq

/-- Appendix G.1. Jensen applies once the lower bound on the absolute
projected mean exceeds the nonnegative target. -/
theorem jensen_imp (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (ha : 0 < a) (hz : 0 < z)
    (h : z ≤ (1-second μ n/2)*|colDot n S| - tang μ n*strength (tangential n S)) :
    cosh (a*z) ≤ H μ a S := by
  apply le_trans _ (jensen hu a S)
  rw [cosh_le_cosh,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hz]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hm := mean_displacement hn hu (S:=S) le_rfl
  rw [abs_sub_comm] at hm
  have ht := abs_sub_le (colDot n S) (colDot (meanDir μ) S) 0
  simp only [sub_zero] at ht
  linarith only [hm,ht,h]

theorem second_le_sq (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (hc : ∀ᵐ u ∂μ, strength (u-n) ≤ δ) : second μ n ≤ δ^2 := by
  rw [second]
  apply le_trans _ (show (∫ _ : Fin k → ℝ, δ^2 ∂μ) ≤ δ^2 by simp)
  refine integral_mono_ae (chord_int hn hu) (integrable_const _) ?_
  filter_upwards [hc] with u h
  exact (strength_sq (u-n)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) h 2)

theorem posterior_far (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (hc : ∀ᵐ u ∂μ, strength (u-n) ≤ δ)
    (ha : 0 < a) (hz : 0 < z) (hM : z+1/2 < (1-δ^2/2)*M)
    (hM' : 0 < M) (hr : M < |colDot n S|) (hH : H μ a S < cosh (a*z)) :
    1/2 < tang μ n*strength (tangential n S) ∧
    1 ≤ 4*tang μ n^2*strength (tangential n S)^2 := by
  have h := lt_of_not_ge (mt (jensen_imp (S:=S) hn hu ha hz) (not_le.mpr hH))
  have hv : 0 < 1-δ^2/2 := pos_of_mul_pos_left (by linarith : 0 < (1-δ^2/2)*M) hM'.le
  have ht : 1/2 < tang μ n*strength (tangential n S) := by
    linarith only [h,hM,mul_le_mul_of_nonneg_right (second_le_sq hn hu hc) (abs_nonneg (colDot n S)),
      mul_lt_mul_of_pos_left hr hv]
  exact ⟨ht,by nlinarith only [ht,sq_nonneg (tang μ n * strength (tangential n S)-1/2)]⟩

end CLRT.Fisher.Posterior

