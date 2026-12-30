module

public import CLRT.SwitchDefs
public import CLRT.OracleRadius
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.Switch

/-- `prop:switch`. The CDF of the squared normal is differentiable
with positive derivative at each positive endpoint. -/
theorem density {z : ℝ} (hz : 0 < z) : HasDerivAt F (f₁ z) z ∧ 0 < f₁ z := by
  obtain ⟨d,K,hd,_,he⟩ := Scale.chi_cdf_taylor hz
  have h : HasDerivAt F d z := by
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun t => K * |t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have hh := (tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0:ℝ)}ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ)))).abs.const_mul K
      simpa only [id,abs_zero,mul_zero] using hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t hne
    have ht' : t ≠ 0 := hne
    have h₁ := he (z+t)
    rw [add_sub_cancel_left] at h₁
    rw [Real.norm_eq_abs,smul_eq_mul,← div_eq_inv_mul,
      div_sub' ht',mul_comm t d,abs_div,div_le_iff₀ (abs_pos.mpr ht'),mul_assoc,← sq,sq_abs]
    exact h₁
  rw [f₁,h.deriv]
  exact ⟨h,hd⟩

/-- `prop:switch`. The leading disagreement coefficient is strictly
positive for every interior level and k=n+2. -/
theorem constant_pos (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : 0 < constant n hα := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have hν : 0 < (n:ℝ)+1 := by positivity
  apply Rates.lm_constant_pos _ (Scale.chi_id_integrable (n+1)).abs hz (density hz).2
  exact (chiSqLaw_interval n le_rfl hν).trans_le (measure_mono fun _ h => h.2.ne)

/-- `prop:switch`, `eq:calibration-large`. Squaring the acceptance radius
at zero residual gives the expansion on the original q scale. -/
theorem cutoff_expansion (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun q => q * (knownCritical n α q - (zStar hα)^2)) atTop
      (𝓝 ((zStar hα)^2 * ((n:ℝ)+1))) := by
  have hc : Tendsto (knownCritical n α) atTop (𝓝 ((zStar hα)^2)) :=
    FirstOrder.cutoff_limit (n+1) hα
  have hr := Oracle.radius_limit n hα (q := fun q : ℝ => q) tendsto_id
    (tendsto_const_nhds (x := (0:ℝ)))
  simp only [Oracle.radius,zero_div,sub_zero,mul_one] at hr
  have hh := hr.mul (hc.sqrt.add_const (zStar hα))
  rw [Real.sqrt_sq (zStar_spec hα).1.le,
    show zStar hα * ((n:ℝ)+1) / 2 * (zStar hα + zStar hα) =
      (zStar hα)^2 * ((n:ℝ)+1) by ring] at hh
  refine hh.congr fun q => ?_
  have hp : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  rw [mul_assoc,mul_comm (_ - _) (_ + _),← sq_sub_sq,Real.sq_sqrt hp.le]

/-- `prop:switch`. Integrating the conditional CDF difference over the
independent residual gives the same leading coefficient for large q. -/
theorem conditional_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun q => q * conditional n hα q) atTop (𝓝 (constant n hα)) := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  exact Rates.conditional_lm_limit (chiSqLaw (n+1)) (Scale.chi_id_integrable (n+1)).abs
    (FirstOrder.cutoff_limit (n+1) hα) (cutoff_expansion n hα)
    (chiCalibration 0).continuous.measurable (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (density hz).1 hz (density hz).2

open ProbabilityTheory

/-- `prop:switch`. Integrate over the representation q=(R+Y)²+W,
with Y standard normal and W an independent chi-square residual. -/
theorem mixed_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun R : ℝ => R^2 * ∫ p, conditional n hα ((R+p.1)^2+p.2)
      ∂(gaussianReal 0 1).prod (chiSqLaw (n+1))) atTop (𝓝 (constant n hα)) := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have hi := Scale.chi_id_integrable 1
  rw [chiSqLaw_one] at hi
  have hi' : Integrable (fun y : ℝ => y^2) (gaussianReal 0 1) :=
    hi.comp_measurable (by fun_prop)
  exact Rates.clrt_lm_formula ((gaussianReal 0 1).prod (chiSqLaw (n+1)))
    measurable_fst measurable_snd (Measure.quasiMeasurePreserving_snd.ae
      (chiSqLaw_nonneg (n+1))) (hi'.comp_fst _)
    (chiSqLaw (n+1)) (Scale.chi_id_integrable (n+1)).abs
    (knownCritical_measurable n hα) (FirstOrder.cutoff_limit (n+1) hα)
    (cutoff_expansion n hα) (chiCalibration 0).continuous.measurable
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (density hz).1 hz (density hz).2

end CLRT.Switch
