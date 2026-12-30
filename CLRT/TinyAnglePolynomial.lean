module

public import CLRT.UpperComplex

/-! Polynomial comparison on two intervals in `eq:tiny-angle`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace CLRT.AngularMixture

variable {m : ℕ}

/-- The polynomial after division by the squared angle and rescaling. -/
def anglePoly (a : Fin m → ℂ) (x : ℝ) : ℂ := ∑ i, a i * (x : ℂ) ^ (i : ℕ)

private theorem poly_ne {a : Fin m → ℂ} (ha : a ≠ 0) :
    ∃ x ∈ Icc (1:ℝ) 2, anglePoly a x ≠ 0 := by
  by_contra! hn
  let p := ∑ i : Fin m, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Ioo_infinite (by norm_num : (1:ℝ) < 2)).image
      Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    simpa [p, Polynomial.eval_finsetSum, anglePoly] using hn x (Ioo_subset_Icc_self hx)
  apply ha
  funext i
  have h := congrArg (fun q => (q : Polynomial ℂ).coeff i.val) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using h

private def polyNorm (a : Fin m → ℂ) := ∫ x in (1:ℝ)..2, ‖anglePoly a x‖

private theorem polyNorm_pos {a : Fin m → ℂ} (ha : a ≠ 0) : 0 < polyNorm a := by
  obtain ⟨x,hx,hp⟩ := poly_ne ha
  exact intervalIntegral.integral_pos (by norm_num) (by unfold anglePoly; fun_prop)
    (fun _ _ => norm_nonneg _) ⟨x,hx,norm_pos_iff.mpr hp⟩

private theorem polyNorm_cont : Continuous (polyNorm (m := m)) := by
  unfold polyNorm
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  simp only [anglePoly]
  fun_prop

private theorem anglePoly_smul (a : Fin m → ℂ) (b : ℂ) (x : ℝ) :
    anglePoly (b • a) x = b * anglePoly a x := by
  simp [anglePoly, Finset.mul_sum, mul_assoc]

/-- `eq:tiny-angle`. Comparison of the supremum on [0,1] and
the absolute integral on [1,2], uniformly in the coefficients. -/
theorem anglePoly_bound (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : Fin m → ℂ) (x : ℝ), x ∈ Icc 0 1 →
      ‖anglePoly a x‖ ≤ M * (∫ y in (1:ℝ)..2, ‖anglePoly a y‖) := by
  let K := sphere (0 : Fin m → ℂ) 1 ×ˢ Icc (0:ℝ) 1
  have hne (a : Fin m → ℂ) (ha : a ∈ sphere (0 : Fin m → ℂ) 1) : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hc : ContinuousOn (fun p : (Fin m → ℂ) × ℝ => ‖anglePoly p.1 p.2‖ / polyNorm p.1) K :=
    ContinuousOn.div (by unfold anglePoly; fun_prop) (polyNorm_cont.comp continuous_fst).continuousOn
      (fun p hp => (polyNorm_pos (hne _ hp.1)).ne')
  obtain ⟨B,hB⟩ := ((isCompact_sphere _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,fun a x hx => ?_⟩
  by_cases ha : a = 0
  · simp [ha, anglePoly]
  let b := (‖a‖ : ℂ)⁻¹
  have hb : 0 < ‖b‖ := by simpa [b] using norm_pos_iff.mpr ha
  have hu : b • a ∈ sphere (0 : Fin m → ℂ) 1 := by
    simp [b, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have h := hB (b • a,x) ⟨hu,hx⟩
  change ‖‖anglePoly (b • a) x‖ / polyNorm (b • a)‖ ≤ B at h
  have h' := (div_le_iff₀ (polyNorm_pos (hne _ hu))).mp
    (((Real.le_norm_self _).trans h).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  simp only [polyNorm, anglePoly_smul, norm_mul, intervalIntegral.integral_const_mul] at h'
  rw [mul_left_comm (|B|+1)] at h'
  exact (mul_le_mul_iff_right₀ hb).mp h'

end CLRT.AngularMixture
