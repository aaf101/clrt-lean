module
public import CLRT.KummerMellinCrossing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Differentiation under the integral in the real Mellin integral of `sec:logproof`. -/
@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CLRT.Kummer.Mellin
variable {s x : ℝ}

private def power (s x t : ℝ) := shape x t * t^(s-1)

private theorem major {δ r t : ℝ} (hδ : 0<δ) (ht : 0<t) (hr : r ∈ Ioo (s-δ) (s+δ)) :
    ‖power r x t * log t‖ ≤ (|power (s-2*δ) x t| + |power (s+2*δ) x t|) / δ := by
  unfold power
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  rw [le_div_iff₀ hδ,mul_assoc,mul_assoc]
  rcases le_total t 1 with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ t^(r-1)*t^(-δ) := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ht.le _)
        rw [abs_of_nonpos (log_nonpos ht.le h),Real.rpow_def_of_pos ht]
        linarith [Real.add_one_le_exp (log t * -δ)]
      _ ≤ _ := by
        rw [← Real.rpow_add ht]
        exact Real.rpow_le_rpow_of_exponent_ge ht h (by linarith [hr.1])
  · apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ t^(r-1)*t^δ := by
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ht.le _)
        rw [abs_of_nonneg (log_nonneg h),Real.rpow_def_of_pos ht]
        linarith [Real.add_one_le_exp (log t * δ)]
      _ ≤ _ := by
        rw [← Real.rpow_add ht]
        exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hr.2])


private theorem power_deriv {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun r => power r x t) (power s x t * log t) s := by
  unfold power
  simp_rw [Real.rpow_def_of_pos ht]
  convert ((((hasDerivAt_id' s).sub_const 1).const_mul (log t)).exp.const_mul
    (shape x t)) using 1
  simp
  ring

private theorem power_int_deriv (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 0 < x) :
    IntegrableOn (fun t => power s x t * log t) (Ioi 0) ∧
      HasDerivAt (fun u => ∫ t in Ioi (0:ℝ), power u x t)
        (∫ t in Ioi (0:ℝ), power s x t * log t) s := by
  let δ := min (1+s) (-s) / 4
  have hδ : 0 < δ := div_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2])) (by norm_num)
  have hs₁ : s-2*δ ∈ Ioo (-1:ℝ) 0 := by
    unfold δ at *
    constructor <;> linarith [min_le_left (1+s) (-s),hδ,hs.2]
  have hs₂ : s+2*δ ∈ Ioo (-1:ℝ) 0 := by
    unfold δ at *
    constructor <;> linarith [min_le_right (1+s) (-s),hδ,hs.1]
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => power u x t) (F' := fun u t => power u x t * log t)
    (Ioo_mem_nhds (sub_lt_self s hδ) (lt_add_of_pos_right s hδ)) _
    (integral hs hx).1 _ _
    (((integral hs₁ hx).1.abs.add (integral hs₂ hx).1.abs).div_const δ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
    exact power_deriv ht
  · filter_upwards with u
    unfold power shape
    fun_prop
  · unfold power shape
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    exact major hδ ht hu


private theorem tilt_neg (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 1/2 < x) (hz : (M s x).re = 0)
    {g : ℝ → ℝ} (hg : StrictMonoOn g (Ioi 0)) (hi : IntegrableOn
      (fun t => power s x t * g t) (Ioi 0)) :
    (∫ t in Ioi (0:ℝ), power s x t * g t) < 0 := by
  obtain ⟨c,hc,hc₀,hc₁,hc₂⟩ := crossing hx
  obtain ⟨hp,hp'⟩ := integral hs (by linarith : 0<x)
  let f := fun t => power s x t * g c - power s x t * g t
  have hf : IntegrableOn f (Ioi 0) := (hp.mul_const _).sub hi
  have hlo (t : ℝ) (ht : t ∈ Ioo (0:ℝ) c) : 0 < f t := by
    unfold f power
    rw [← mul_sub]
    exact mul_pos (mul_pos (hc₁ t ht) (rpow_pos_of_pos ht.1 _))
      (sub_pos.mpr (hg ht.1 hc ht.2))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 ≤ f t
    rcases lt_trichotomy t c with ha|rfl|ha
    · exact (hlo t ⟨ht,ha⟩).le
    · simp [f]
    unfold f power
    rw [← mul_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hc₂ t ha).le
      (rpow_nonneg (le_of_lt ht) _)) (sub_nonpos.mpr (hg hc ht ha).le)
  have hpos : 0 < ∫ t in Ioi (0:ℝ), f t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnn hf).mpr
    have hsub : Ioo (0:ℝ) c ⊆ Function.support f ∩ Ioi 0 := fun t ht =>
      ⟨(hlo t ht).ne',ht.1⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo,sub_zero]; positivity)
      (measure_mono hsub)
  change IntegrableOn (fun t => power s x t) (Ioi 0) at hp
  change (∫ t in Ioi (0:ℝ), power s x t) = _ at hp'
  unfold f at hpos
  rw [integral_sub (hp.mul_const _) hi,integral_mul_const,hp',hz,mul_zero,zero_mul,
    zero_sub,neg_pos] at hpos
  exact hpos


/-- Differentiating under the integral gives a strict downward crossing in the weighted integral. -/
theorem derivative_at_zero (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 1/2 < x) (hz : M s x = 0) :
    IntegrableOn (fun t => shape x t * t^(s-1) * log t) (Ioi 0) ∧
    HasDerivAt (fun u : ℝ => Gamma u * (M u x).re)
      (∫ t in Ioi (0:ℝ), shape x t * t^(s-1) * log t) s ∧
    (∫ t in Ioi (0:ℝ), shape x t * t^(s-1) * log t) < 0 := by
  have hx' : 0<x := by linarith
  obtain ⟨hi,hd⟩ := power_int_deriv hs hx'
  refine ⟨hi,hd.congr_of_eventuallyEq ?_,
    tilt_neg hs hx (by rw [hz]; rfl) strictMonoOn_log hi⟩
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  exact (integral hu hx').2.symm

/-- The derivative in the first parameter is strictly positive at a real root. -/
theorem positive_deriv (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 1/2 < x) (hz : M s x = 0) :
    (deriv (fun z => M z x) s).re > 0 := by
  have hγ : DifferentiableAt ℝ Gamma s := by
    apply Real.differentiableAt_Gamma
    rintro (_|m)
    · simpa using hs.2.ne
    push_cast
    linarith [hs.1,Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨_,hd,ht⟩ := derivative_at_zero hs hx hz
  have h := hd.unique (hγ.hasDerivAt.mul ((entire_s x s).hasDerivAt.real_of_complex))
  rw [h,hz,Complex.zero_re,mul_zero,zero_add] at ht
  have hγ' := Gamma_pos_of_pos (by linarith [hs.1] : 0 < s+1)
  rw [Gamma_add_one hs.2.ne] at hγ'
  exact pos_of_mul_neg_right ht (le_of_not_gt fun ha =>
    (mul_neg_of_neg_of_pos hs.2 ha).not_ge hγ'.le)


private theorem no_later_zero (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 1/2 < x) (hz : M s x = 0)
    {r : ℝ} (hr : r ∈ Ioo (-1:ℝ) 0) (hsr : s < r) : M r x ≠ 0 := by
  obtain ⟨hi,he⟩ := integral hr (by linarith : 0<x)
  let g : ℝ → ℝ := fun t => t^(r-s)
  have hg : StrictMonoOn g (Ioi 0) := fun _ ha _ _ hab =>
    rpow_lt_rpow (le_of_lt ha) hab (sub_pos.mpr hsr)
  have heq : (fun t => power s x t * g t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => shape x t * t^(r-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold power g
    rw [mul_assoc,← Real.rpow_add ht,show s-1+(r-s) = r-1 by ring]
  have hl := tilt_neg hs hx (by rw [hz]; rfl) hg ((integrable_congr heq).mpr hi)
  intro h
  rw [integral_congr_ae heq,he,h,Complex.zero_re,mul_zero] at hl
  exact hl.false

/-- Single crossing of the *kernel* also gives uniqueness without appealing to analytic
continuation of the parameter derivative. -/
theorem unique (hx : 1/2 < x) : ∃! s : ℝ, s ∈ Ioo (-1:ℝ) 0 ∧ M s x = 0 := by
  obtain ⟨s,hs,hz⟩ := exists_root hx
  refine ⟨s,⟨hs,hz⟩,?_⟩
  rintro r ⟨hr,he⟩
  rcases lt_trichotomy r s with h|h|h
  · exact (no_later_zero hr hx he hs h hz).elim
  · exact h
  exact (no_later_zero hs hx hz hr h he).elim

end CLRT.Kummer.Mellin
