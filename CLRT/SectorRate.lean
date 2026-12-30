module

public import CLRT.SectorQuadratic
import all CLRT.SectorMoment
import all CLRT.SectorAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate
namespace CLRT.Sector
variable {F : ℝ × ℂ × ℂ → ℂ} {K R : ℝ} {p : ℂ × ℂ}

private theorem scaled_bound (m : ℕ) (hR : 0 < R) (hp : p ∈ parameters K)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hz : ‖F (0,p)‖ ≤ B)
    (hF : ∀ p ∈ parameters K, ∀ t ∈ Icc (0:ℝ) (1/2), ‖F (t,p) - F (0,p)‖ ≤ C*t^2)
    {s : ℝ} (hs : 0 < s) :
    ‖scaled m R F p s - (gaussWeight m s:ℂ) * F (0,p)‖ ≤
      ‖gaussWeight (m+2) s‖ * ((C+4*B)/R^2) := by
  have he : ‖gaussWeight (m+2) s‖ * ((C+4*B)/R^2) =
      ‖gaussWeight m s‖ * ((C+4*B)*(s/R)^2) := by
    unfold gaussWeight
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_add]
    ring
  rw [he,scaled]
  rcases le_or_gt s (R/2) with h|h
  · rw [indicator_of_mem (show s ∈ Iic (R/2) from h),←mul_sub,norm_mul,Complex.norm_real]
    refine mul_le_mul_of_nonneg_left ((hF p hp _ ⟨by positivity,
      (div_le_iff₀ hR).mpr (by linarith)⟩).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · rw [indicator_of_notMem (show s ∉ Iic (R/2) from h.not_ge),zero_sub,norm_neg,
      norm_mul,Complex.norm_real]
    refine mul_le_mul_of_nonneg_left (hz.trans ?_) (norm_nonneg _)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      ((le_div_iff₀ hR).mpr (by linarith) : 1/2 ≤ s/R) 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hB,mul_nonneg hC (sq_nonneg (s/R))]

theorem quadratic_average (m : ℕ) (hq : Quadratic K F)
    (hf : ContinuousOn F ((Icc (0:ℝ) (1/2)) ×ˢ parameters K)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ p ∈ parameters K,
      ‖edgeAverage m R F p - (halfMoment m : ℂ) * F (0,p)‖ ≤ M / R^2 := by
  obtain ⟨B,h⟩ := (isCompact_Icc.prod (parameters_compact K)).exists_bound_of_continuousOn hf
  obtain ⟨C,hC,hF⟩ := hq
  let V := ∫ s in Ioi (0:ℝ), ‖gaussWeight (m+2) s‖
  have hv : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  refine ⟨V*(C+4*|B|),by positivity,?_⟩
  intro R hR p hp
  let L := fun s : ℝ => (gaussWeight m s:ℂ)*F (0,p)
  have hl : Integrable L (volume.restrict (Ioi 0)) :=
    (gaussWeight_integrable m).ofReal.mul_const _
  have he : ∫ s in Ioi (0:ℝ), L s = ↑(halfMoment m) * F (0,p) := by
    rw [halfMoment,←integral_complex_ofReal,←integral_mul_const]
  have hi := (gaussWeight_integrable (m+2)).norm.mul_const ((C+4*|B|)/R^2)
  have hbound : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ‖(scaled m R F p - L) s‖ ≤ ‖gaussWeight (m+2) s‖ * ((C+4*|B|)/R^2) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
      scaled_bound m hR hp hC (abs_nonneg B)
        ((h (0,p) ⟨⟨le_rfl,by norm_num⟩,hp⟩).trans (le_abs_self B)) hF hs
  have hs := hi.mono' ((scaled_meas m hR hp hf).sub hl.aestronglyMeasurable) hbound
  have hsc : Integrable (scaled m R F p) (volume.restrict (Ioi 0)) := by
    simpa only [sub_add_cancel] using hs.add hl
  rw [scaled_eq m hR,←he,←integral_sub hsc hl]
  exact (norm_integral_le_of_norm_le hi hbound).trans_eq (by rw [integral_mul_const,←mul_div_assoc])

theorem near_rate (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ p ∈ parameters K,
      ‖(↑(√(2/π)) : ℂ) * edgeAverage 0 R (nearAmplitude n) p - g n (p.2^2)‖ ≤ M/R^2 := by
  obtain ⟨M,hM,hm⟩ := quadratic_average 0 (near_quadratic n K) (near_cont n K)
  refine ⟨√(2/π)*M,by positivity,?_⟩
  intro R hR p hp
  have he : (↑(√(2/π)) : ℂ) * (↑(halfMoment 0) * nearAmplitude n (0,p)) = g n (p.2^2) := by
    rw [←mul_assoc,←Complex.ofReal_mul,halfMoment_zero,Complex.ofReal_one,one_mul]
    simp [nearAmplitude]
  rw [←he,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hm R hR p hp) (by positivity)

theorem far_rate (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ p ∈ parameters K,
      ‖edgeAverage (n+2) R (farAmplitude n) p - 1‖ ≤ M/R^2 := by
  obtain ⟨M,hM,hm⟩ := quadratic_average (n+2) (far_quadratic n K) (far_cont n K)
  refine ⟨M,hM,?_⟩
  intro R hR p hp
  have he : (↑(halfMoment (n+2)) : ℂ) * farAmplitude n (0,p) = 1 := by
    rw [show farAmplitude n (0,p) = g n 0 by simp [farAmplitude],mul_comm]
    exact g_zero n
  rw [←he]
  exact hm R hR p hp

end CLRT.Sector
