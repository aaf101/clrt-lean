module

public import CLRT.Shift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
namespace CLRT
open Conditional (gaussian)

variable {k : ℕ}

/-- Appendix `sec:Fproperties`. Normalize a centered Gaussian column.
Its value at zero has no effect on the resulting measure when k > 0. -/
def direction (s : Fin k → ℝ) : Fin k → ℝ :=
  (Real.sqrt (colSq s))⁻¹ • s

theorem direction_measurable : Measurable (direction (k := k)) := by
  unfold direction colSq
  fun_prop

def directions (k : ℕ) : Measure (Fin k → ℝ) :=
  (gaussian (0 : Fin k → ℝ)).map direction

instance (k : ℕ) : IsProbabilityMeasure (directions k) :=
  (Measure.isProbabilityMeasure_map_iff direction_measurable.aemeasurable).mpr inferInstance

theorem colSq_smul (r : ℝ) (s : Fin k → ℝ) : colSq (r • s) = r ^ 2 * colSq s := by
  simp [colSq, mul_pow, Finset.mul_sum]

theorem rotate_smul (H : Vec k ≃ₗᵢ[ℝ] Vec k) (r : ℝ) (s : Fin k → ℝ) :
    rotate H (r • s) = r • rotate H s := by
  unfold rotate
  rw [show (WithLp.toLp 2 (r • s) : Vec k) = r • WithLp.toLp 2 s from rfl, map_smul]
  rfl

/-- `sec:Fproperties`. Invariance of the spherical law. -/
theorem directions_rotate (H : Vec k ≃ₗᵢ[ℝ] Vec k) :
    (directions k).map (rotate H) = directions k := by
  have hd : rotate H ∘ direction = direction ∘ rotate H := by
    funext s
    have he : colSq (rotate H s) = colSq s := by
      simpa [colSq, sq, colDot] using rotate_dot H s s
    simp only [Function.comp_apply, direction, rotate_smul, he]
  unfold directions
  rw [Measure.map_map (rotate_measurable H) direction_measurable, hd,
    ← Measure.map_map direction_measurable (rotate_measurable H), rotate_gaussian]

theorem norm_positive_ae (j : Fin k) :
    ∀ᵐ s ∂gaussian (0 : Fin k → ℝ), 0 < colSq s := by
  have h : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hj : ∀ᵐ s ∂gaussian (0 : Fin k → ℝ), s j ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact Measure.pi_hyperplane (fun _ => gaussianReal 0 1) j 0
  filter_upwards [hj] with s hs
  exact (sq_pos_of_ne_zero hs).trans_le (Finset.single_le_sum
    (f := fun i => s i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem directions_unit (j : Fin k) :
    ∀ᵐ u ∂directions k, colSq u = 1 := by
  have hm : Measurable (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  rw [directions, ae_map_iff direction_measurable.aemeasurable
    (measurableSet_eq_fun hm measurable_const)]
  filter_upwards [norm_positive_ae j] with s hs
  rw [direction, colSq_smul, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- `sec:Fproperties`. j names the chosen coordinate. k is the dimension. -/
def sphereF (j : Fin k) (w : ℝ) := ∫ u, Real.exp (Real.sqrt w * u j) ∂directions k

theorem sphereF_measurable (j : Fin k) : Measurable (sphereF j) := by
  have hm : Measurable (fun p : ℝ × (Fin k → ℝ) => Real.exp (Real.sqrt p.1 * p.2 j)) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem coordinate_exp (j : Fin k) (r : ℝ) :
    Integrable (fun u => Real.exp (r * u j)) (directions k) := by
  refine (integrable_const (Real.exp |r|)).mono'
    (show Measurable (fun u : Fin k → ℝ => Real.exp (r * u j)) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [directions_unit j] with u hu
  have he : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
  have hle : |u j| ≤ 1 := by nlinarith [sq_abs (u j)]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) hle))

private theorem sphereF_cosh (j : Fin k) (w : ℝ) :
    sphereF j w = ∫ u, Real.cosh (Real.sqrt w * u j) ∂directions k := by
  have hneg : (directions k).map (fun x => -x) = directions k :=
    directions_rotate (LinearIsometryEquiv.neg ℝ (E := Vec k))
  have hmeas : Measurable (fun u : Fin k → ℝ => Real.exp (Real.sqrt w * u j)) := by fun_prop
  have he := integral_map_of_stronglyMeasurable (μ := directions k)
    measurable_neg hmeas.stronglyMeasurable
  rw [hneg] at he
  simp only [Pi.neg_apply, mul_neg, ← neg_mul] at he
  simp only [sphereF, Real.cosh_eq, ← neg_mul, integral_div,
    integral_add (coordinate_exp j _) (coordinate_exp j _)]
  linarith only [he]

theorem sphereF_monotone (j : Fin k) : Monotone (sphereF j) := by
  have hi (r : ℝ) : Integrable (fun u => Real.cosh (r * u j)) (directions k) := by
    simp only [Real.cosh_eq, ← neg_mul]
    exact ((coordinate_exp j r).add (coordinate_exp j (-r))).div_const _
  intro x y h
  rw [sphereF_cosh, sphereF_cosh]
  apply integral_mono (hi _) (hi _)
  intro u
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (abs_nonneg _)

/-- `sec:dual`. Direction averaging at any vector equals the one-dimensional
spherical exponential moment evaluated at the squared length. -/
theorem direction_average (j : Fin k) (v : Fin k → ℝ) :
    (∫ u, Real.exp (colDot u v) ∂directions k) = sphereF j (colSq v) := by
  obtain ⟨H, hH⟩ := rotate_exists (aligned j (colSq v)) v (aligned_sq j v)
  have hm : Measurable (fun u => Real.exp (colDot u v)) := by
    unfold colDot
    fun_prop
  have he := integral_map_of_stronglyMeasurable (μ := directions k)
    (rotate_measurable H) hm.stronglyMeasurable
  rw [directions_rotate] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  have h : colDot (rotate H u) v = colDot u (aligned j (colSq v)) := by
    rw [← rotate_dot H u (aligned j (colSq v)), hH]
  simp only [h]
  simp [colDot, aligned, mul_ite, mul_comm]

end CLRT
