module

public import CLRT.FirstOptimal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.FirstOrder
open Inversion

variable {k n : ℕ} {α ξ δ : ℝ} {w : ℝ → ℝ}

private theorem weighted_strict (C : Coordinates) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (ψ φ : Test (Columns k)) (R : ℝ)
    (hlt : ∀ β, β ≠ C.β₀ → profile ψ R (coefficient C β) < profile φ R (coefficient C β)) :
    averageError C w ψ R < averageError C w φ R := by
  have hw : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  let f := fun (χ : Test (Columns k)) β => profile χ R (coefficient C β) * w β
  have hf (χ : Test (Columns k)) : Integrable (f χ) volume := by
    refine hw.bdd_mul (c := 1)
      ((profile_meas χ R).comp (coefficient_continuous C).measurable).aestronglyMeasurable
      (ae_of_all _ fun β => ?_)
    have h : profile χ R (coefficient C β) ∈ Icc (0:ℝ) 1 := avgMiss_mem _ _
    change ‖profile χ R (coefficient C β)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hb : ∀ᵐ β : ℝ, β ≠ C.β₀ := by simp [ae_iff]
  have hle : f ψ ≤ᵐ[volume] f φ :=
    hb.mono fun β hβ => mul_le_mul_of_nonneg_right (hlt β hβ).le (hn β)
  refine lt_of_le_of_ne (integral_mono_ae (hf ψ) (hf φ) hle) fun e => ?_
  have hz : (f φ - f ψ) =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae
      (hle.mono fun β h => sub_nonneg.mpr h) ((hf φ).sub (hf ψ))).mp
    rw [integral_sub (hf φ) (hf ψ)]
    exact sub_eq_zero.mpr e.symm
  have hw0 : w =ᵐ[volume] 0 := by
    filter_upwards [hb,hz] with β hb he
    refine le_antisymm (le_of_not_gt ?_) (hn β)
    intro h
    exact (sub_pos.mpr (mul_lt_mul_of_pos_right (hlt β hb) h)).ne' he
  have := integral_congr_ae hw0
  simp [hi] at this


/-- Strict error ordering for all radii in the discussion of `prop:firstorder`.
The density need not be continuous or positive at the null for this part. -/
theorem strict_error (C : Coordinates) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ δ) {R : ℝ} (hr : 0 < R) :
    averageError C w (asTest ψ (n+2)) R < averageError C w (clrtLevel n hα).1 R := by
  apply weighted_strict C hn hi
  intro β hβ
  let x := (R*(coefficient C β).1,R*(coefficient C β).2)
  have hx : x.1 ≠ 0 := mul_ne_zero hr.ne'
    (div_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero C.hr₁) (sub_ne_zero.mpr hβ))
      (axisNorm_pos C β).ne')
  have hh : ∀ᵐ u ∂directions (n+2), gainFloor δ x.1 x.2 ≤
      missAt (clrtLevel n hα).1 x u - missAt (asTest ψ (n+2)) x u := by
    refine (directions_unit 0).mono fun u hu => ?_
    unfold missAt
    rw [sub_sub_sub_cancel_left]
    exact hψ.gain _ _ _ hu hx
  have hi' := integral_mono_ae (integrable_const _) ((missAt_int _ _).sub (missAt_int _ _)) hh
  simp only [Pi.sub_apply] at hi'
  rw [integral_const,probReal_univ,one_smul,integral_sub (missAt_int _ _) (missAt_int _ _)] at hi'
  exact sub_pos.mp ((gainFloor_pos hψ.positive hx _).trans_le hi')


/-- The class used in `prop:firstorder` allows randomized, asymmetric
rules. Each of their average errors bounds its pointwise infimum. -/
theorem inf_le_error (C : Coordinates) (hn : ∀ β, 0 ≤ w β)
    (ψ : LevelTest k α) (R : ℝ) :
    (⨅ χ : LevelTest k α, averageError C w χ.1 R) ≤ averageError C w ψ.1 R := by
  refine ciInf_le ⟨0, ?_⟩ ψ
  rintro _ ⟨χ,rfl⟩
  exact integral_nonneg fun β => mul_nonneg (avgMiss_mem _ _).1 (hn β)

/-- `prop:firstorder` and `cor:infinity`: every common improvement has
a smaller error at each positive radius, with relative error tending to
one from below. The upper bound on its WAP gain is itself o(1/R). -/
theorem relative_improvement (C : Coordinates) (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) (hp : 0 < w C.β₀)
    (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ δ) :
    let M := averageError C w (clrtLevel n hα).1
    let J := averageError C w (asTest ψ (n+2))
    let I := fun R => ⨅ χ : LevelTest (n+2) α, averageError C w χ.1 R
    (∀ R, 0 < R → I R ≤ J R ∧ J R < M R ∧ J R / M R < 1) ∧
    Tendsto (fun R => J R / M R) atTop (𝓝 1) ∧
    Tendsto (fun R => R * (M R - J R)) atTop (𝓝 0) ∧
    Tendsto (fun R => R * (M R - I R)) atTop (𝓝 0) := by
  intro M J I
  let χ : LevelTest (n+2) α := ⟨asTest ψ (n+2),fun m => (condSimilar_null hψ.size m).le⟩
  have hl (R : ℝ) : I R ≤ J R := inf_le_error C hn χ R
  have hu (R : ℝ) (hr : 0 < R) : J R < M R := strict_error C hn hi hα hψ hr
  obtain ⟨hM,hI⟩ := optimal n hα C hw hn hi hc
  have hL := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (zStar_spec hα).1)
    (abs_pos.mpr (div_ne_zero C.hr₂ C.hr₁))) hp
  obtain ⟨hr,hg⟩ := relative_error (J := J) hL hM hI
    ((eventually_gt_atTop 0).mono fun R hR => ⟨hl R,(hu R hR).le⟩)
  refine ⟨?_,hr,hg,?_⟩
  · intro R hR
    have hj : 0 ≤ J R := integral_nonneg fun β => mul_nonneg (avgMiss_mem _ _).1 (hn β)
    exact ⟨hl R,hu R hR,(div_lt_one (hj.trans_lt (hu R hR))).mpr (hu R hR)⟩
  · simpa only [mul_sub,sub_self] using hM.sub hI

end CLRT.FirstOrder
