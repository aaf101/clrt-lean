module

public import CLRT.PoleCalibrationTaylor
public import CLRT.ResidualCDF
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Scale

private def G (z : ℂ) := radialCDF 0 (Complex.sqrt z)

open scoped ComplexOrder in
private theorem G_real {c : ℝ} (hc : 0 < c) :
    G c = ↑((chiSqLaw 1).real (Iic c)) := by
  rw [G,Complex.sqrt_of_nonneg (by exact_mod_cast hc.le),Complex.ofReal_re,
    radialCDF_real _ (Real.sqrt_pos.mpr hc),Real.sq_sqrt hc.le]

open scoped ComplexOrder in
private theorem G_deriv {c : ℝ} (hc : 0 < c) :
    0 < (deriv G c).re := by
  have h := ((radialCDF_analytic 0 _).differentiableAt.hasDerivAt.comp (c:ℂ)
    (Complex.hasDerivAt_sqrt (Complex.ofReal_mem_slitPlane.mpr hc)))
  have he : (c:ℂ)^(-(1:ℂ)/2) = (Complex.sqrt c)⁻¹ := by
    rw [neg_div,Complex.cpow_neg,one_div,Complex.sqrt]
  change 0 < (deriv (radialCDF 0 ∘ Complex.sqrt) c).re
  rw [h.deriv, he, Complex.sqrt_of_nonneg (by exact_mod_cast hc.le),Complex.ofReal_re,
    radialCDF_deriv_real 0 (Real.sqrt_pos.mpr hc),← Complex.ofReal_inv,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos (radialCDF_deriv_pos 0 (Real.sqrt_pos.mpr hc)) (by positivity)


theorem chi_cdf_abs (x : ℝ) : |(chiSqLaw 1).real (Iic x)| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private theorem cdf_far {c x d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hx : r ≤ |x-c|) :
    |(chiSqLaw 1).real (Iic x) - (chiSqLaw 1).real (Iic c) - d*(x-c)| ≤
      (2/r^2 + d/r)*(x-c)^2 := by
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_pos hd,add_mul]
  apply add_le_add
  · refine (add_le_add (chi_cdf_abs _) (chi_cdf_abs _)).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (x-c)]
  · rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    nlinarith [sq_abs (x-c)]

/-- A global Taylor bound, including negative arguments of the CDF.
This permits direct integration under the residual chi-square law. -/
theorem chi_cdf_taylor {c : ℝ} (hc : 0 < c) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ x : ℝ,
    |(chiSqLaw 1).real (Iic x) - (chiSqLaw 1).real (Iic c) - d*(x-c)| ≤ K*(x-c)^2 := by
  have hd := G_deriv hc
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (Complex.isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr hc))
  have hf : DifferentiableOn ℂ G (closedBall c r) := by
    intro z hz
    exact ((radialCDF_analytic 0 _).differentiableAt.comp z
      (Complex.hasDerivAt_sqrt (hs hz)).differentiableAt).differentiableWithinAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  have ht := (pole_taylor hr hf hK).2
  refine ⟨_,max (2/r^2+(deriv G c).re/r) (4*K/r^2),hd,lt_max_of_lt_left (by positivity),?_⟩
  intro x
  rcases le_total r |x-c| with h | h
  · exact (cdf_far hd hr h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hm : (x:ℂ) ∈ closedBall (c:ℂ) r := by
    rwa [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hx := Complex.ofReal_mem_slitPlane.mp (hs hm)
  have hl := (Complex.abs_re_le_norm _).trans (ht _ hm)
  rw [G_real hx,G_real hc,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.sub_re,
    Complex.ofReal_re,Complex.re_ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hl
  rw [mul_comm (deriv G c).re]
  exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end CLRT.Scale

