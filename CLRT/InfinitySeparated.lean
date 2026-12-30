module
public import CLRT.Infinity
import Mathlib.Tactic.Ring

/-! The fixed sphere comparison away from the null in Section 2. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace CLRT

/-- Under a law supported on the part of the sphere separated from the
null by εR, the strict average gain is bounded below independently of
the distribution over this part of the sphere. -/
theorem Improvement.separated_sphere {k : ℕ} {α ξ δ ε R : ℝ} {φ ψ : Test Data}
    (h : Improvement k α ξ φ ψ δ) (hs : CondSimilar α (asTest φ k))
    (W : Measure (Signal k)) [IsProbabilityMeasure W] (hε : 0 < ε) (hR : 0 < R)
    (hr : ∀ᵐ θ ∂W, θ.1^2 + θ.2.1^2 = R^2)
    (hw : ∀ᵐ θ ∂W, ε*R ≤ |θ.1|) :
    0 < δ * ε^2 * R^2 * Real.exp (-(R^2)/2) ∧
    δ * ε^2 * R^2 * Real.exp (-(R^2)/2) ≤
      wap W signalLaw (asTest ψ k) - wap W signalLaw (asTest φ k) := by
  have hp : 0 < W {θ | θ.1 ≠ 0} := by
    have hu : ∀ᵐ θ ∂W, θ ∈ {θ | θ.1 ≠ 0} :=
      hw.mono fun _ hi => abs_pos.mp ((mul_pos hε hR).trans_le hi)
    rw [show W {θ | θ.1 ≠ 0} = 1 from (measure_congr (ae_eq_univ.mpr (ae_iff.mp hu))).trans (measure_univ)]
    exact zero_lt_one
  have hi : Integrable (fun θ => θ.1^2) W := by
    refine (integrable_const (R^2)).mono' (measurable_fst.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hr] with θ ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht.le
  have hl : ε^2*R^2 ≤ ∫ θ, θ.1^2 ∂W := by
    calc
      _ = ∫ _ : Signal k, (ε*R)^2 ∂W := by simp [mul_pow]
      _ ≤ _ := integral_mono_ae (integrable_const _) hi (hw.mono fun θ ht =>
        (pow_le_pow_left₀ (mul_pos hε hR).le ht 2).trans_eq (sq_abs _))
  refine ⟨mul_pos (mul_pos (mul_pos h.positive (sq_pos_of_pos hε)) (sq_pos_of_pos hR))
    (Real.exp_pos _),?_⟩
  apply le_trans _ (h.sphere hs W hr hp).2
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl
    (mul_pos h.positive (Real.exp_pos _)).le)

/-- Section 2. The distance to the origin measures total signal while
the nearest null mean keeps the nuisance column unchanged. -/
theorem signal_distances {k : ℕ} (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    colSq (a • u) + colSq (b • u) = a^2 + b^2 ∧
    IsLeast {d : ℝ | ∃ m : Fin k → ℝ, d =
      Real.sqrt (colSq (a • u) + colSq (b • u - m))} |a| := by
  rw [colSq_smul,colSq_smul,hu,mul_one,mul_one]
  refine ⟨rfl,⟨b • u,?_⟩,?_⟩
  · rw [sub_self,(colSq_eq_zero _).mpr rfl,add_zero,Real.sqrt_sq_eq_abs]
  rintro _ ⟨m,rfl⟩
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

end CLRT

