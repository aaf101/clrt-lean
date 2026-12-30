module

public import CLRT.FirstLimitCritical

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace CLRT

/-- The threshold in `thm:log` and `thm:rates`, twice the standard
normal probability below minus one. -/
def alphaZero : ℝ := 2 * (gaussianReal 0 1).real (Iic (-1))

theorem alphaZero_chi : (chiSqLaw 1).real (Iic 1) = 1 - alphaZero := by
  let μ := gaussianReal 0 1
  have he : (fun x : ℝ => x ^ 2) ⁻¹' (Iic 1) = (Iio (-1) ∪ Ioi 1)ᶜ := by
    ext x
    simp only [mem_preimage,mem_Iic,mem_compl_iff,mem_union,mem_Iio,mem_Ioi,not_or,
      not_lt,← abs_le]
    rw [← sq_abs,← one_pow 2,sq_le_sq₀ (abs_nonneg _) zero_le_one,one_pow]
  have hs : μ.real (Iio (-1)) = μ.real (Iic (-1)) := by
    have hx : ∀ᵐ x ∂μ, x ≠ -1 := by
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
        (show ∀ᵐ x : ℝ, x ≠ -1 from by simp [ae_iff])
    exact measureReal_congr (hx.mono fun x h => (lt_iff_le_and_ne.trans
      (and_iff_left h)))
  have hn : μ.real (Ioi 1) = μ.real (Iio (-1)) := by
    have hh : μ.map (fun x => -x) = μ := by simp [μ,gaussianReal_map_neg]
    have ht : (fun x : ℝ => -x) ⁻¹' Iio (-1) = Ioi 1 := by ext; simp
    conv_rhs => rw [← hh,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iio,ht]
    rfl
  have hd : Disjoint (Iio (-1:ℝ)) (Ioi 1) := disjoint_left.mpr fun x h h' =>
    (show ¬ (1:ℝ) < -1 by norm_num) (lt_trans h' h)
  rw [chiSqLaw_one,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic,
    he, ← measureReal_def,measureReal_compl (measurableSet_Iio.union measurableSet_Ioi),
    measureReal_union hd measurableSet_Ioi,probReal_univ]
  unfold alphaZero
  change 1 - (μ.real (Iio (-1)) + μ.real (Ioi 1)) = 1 - 2 * μ.real (Iic (-1))
  rw [hn,hs,two_mul]


/-- The two regimes in `thm:log` and `thm:rates` correspond exactly to
the sign changes of the quadratic term at z = 1. -/
theorem threshold_regimes {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    (α < alphaZero ↔ 1 < zStar hα ^ 2) ∧
    (α = alphaZero ↔ zStar hα ^ 2 = 1) ∧
    (alphaZero < α ↔ zStar hα ^ 2 < 1) := by
  have h₁ : (chiCalibration 0).F 1 = 1 - alphaZero := alphaZero_chi
  have h₂ : (chiCalibration 0).F (zStar hα^2) = 1-α := FirstOrder.zStar_cdf hα
  have h := (chiCalibration 0).strict
  rw [← h.lt_iff_lt zero_le_one (sq_nonneg _),← h.eq_iff_eq (sq_nonneg _) zero_le_one,
    ← h.lt_iff_lt (sq_nonneg _) zero_le_one,h₁,h₂]
  simp only [sub_lt_sub_iff_left,sub_right_inj,and_self]

end CLRT
