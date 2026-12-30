module

public import CLRT.SingularityPositiveDef
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reassembling integrable kernels from their Taylor coefficients

For `lem:singularity`, the coefficients are real at real centers. The
negative part is confined to the small-P region. Its geometric bound and
the analytic continuation of the signed sum give a common summable bound
on the integrals of the absolute coefficients.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coeff_series {F : ℂ → ℂ} {x z : ℂ} {r : ℝ}
    (ha : AnalyticOnNhd ℂ F (closedBall x r)) (hz : z ∈ ball x r) :
    HasSum (fun j => coeff F x j * (z-x)^j) (F z) := by
  have he := Complex.hasSum_taylorSeries_on_ball
    (ha.differentiableOn.mono ball_subset_closedBall) hz
  convert he using 1
  funext j
  simp only [coeff,smul_eq_mul]
  ring


private theorem sum_integrable {f : ℕ → Ω → ℂ} {g : Ω → ℂ} (hm : AEStronglyMeasurable g μ)
    (hi : ∀ j, Integrable (f j) μ)
    (hs : Summable fun j => ∫ p, ‖f j p‖ ∂μ)
    (he : ∀ p, HasSum (fun j => f j p) (g p)) :
    Integrable g μ ∧ HasSum (fun j => ∫ p, f j p ∂μ) (∫ p, g p ∂μ) := by
  have eq : (fun p => ∑' j, f j p) = g := funext fun p => (he p).tsum_eq
  refine ⟨⟨hm,?_⟩,eq ▸ hasSum_integral_of_summable_integral_norm hi hs⟩
  unfold HasFiniteIntegral
  have h (p) : ‖g p‖ₑ ≤ ∑' j, ‖f j p‖ₑ := by
    rw [← (he p).tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_tsum (fun j => (hi j).aestronglyMeasurable.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top


private theorem norm_integral {g : Ω → ℂ} {w : Ω → ℝ} {A : ℝ}
    (hi : Integrable g μ) (hw : Integrable w μ)
    (h : ∀ p, ‖g p‖ ≤ (g p).re + A * w p) :
    (∫ p, ‖g p‖ ∂μ) ≤ ‖∫ p, g p ∂μ‖ + A * ∫ p, w p ∂μ := by
  have hu := integral_mono hi.norm (hi.re.add (hw.const_mul A)) h
  rw [integral_add' hi.re (hw.const_mul A), integral_re hi,integral_const_mul] at hu
  exact hu.trans (add_le_add_left
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)) _)


variable {F : Ω → ℂ → ℂ} {G : ℂ → ℂ} {x : ℂ} {r M L A : ℝ}

private theorem coefficient_summable {w : Ω → ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ G (closedBall x r))
    (hb : ∀ z ∈ closedBall x r, ‖G z‖ ≤ M)
    (hc : ∀ j, Integrable (fun p => coeff (F p) x j) μ ∧
      (∫ p, coeff (F p) x j ∂μ) = coeff G x j)
    (hw : Integrable w μ) (hL : 0 < L)
    (hne : ∀ j p, ‖coeff (F p) x j‖ ≤ (coeff (F p) x j).re + A * L^j * w p)
    {z : ℂ} (hz : z ∈ ball x r) (hl : ‖z-x‖ * L < 1) :
    Summable fun j : ℕ => ∫ p, ‖coeff (F p) x j * (z-x)^j‖ ∂μ := by
  have hs := summable_geometric_of_lt_one
    (div_nonneg (norm_nonneg (z-x)) hr.le)
    ((div_lt_one hr).mpr (by simpa only [mem_ball,dist_eq_norm] using hz))
  have ht := summable_geometric_of_lt_one (by positivity) hl
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    _ ((hs.mul_left M).add (ht.mul_left (A * ∫ p, w p ∂μ)))
  intro j
  have hu := norm_integral (hc j).1 hw (hne j)
  rw [(hc j).2] at hu
  simp only [norm_mul,norm_pow,integral_mul_const]
  refine (mul_le_mul_of_nonneg_right
    (hu.trans (add_le_add_left (coeff_bound hr ha hb j) _)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow]
  ring


/-- `lem:singularity`. A geometric majorant for the negative part of
the real Taylor coefficients suffices to recover the convergent integral
itself on the smaller disk, together with its continuation value. -/
theorem recover_integral {w : Ω → ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ G (closedBall x r))
    (hb : ∀ z ∈ closedBall x r, ‖G z‖ ≤ M)
    (hf : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall x r))
    (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ)
    (hc : ∀ j, Integrable (fun p => coeff (F p) x j) μ ∧
      (∫ p, coeff (F p) x j ∂μ) = coeff G x j)
    (hw : Integrable w μ) (hL : 0 < L)
    (hne : ∀ j p, ‖coeff (F p) x j‖ ≤ (coeff (F p) x j).re + A * L^j * w p)
    {z : ℂ} (hz : z ∈ ball x r) (hl : ‖z-x‖ * L < 1) :
    Integrable (fun p => F p z) μ ∧ (∫ p, F p z ∂μ) = G z := by
  have hs := coefficient_summable hr ha hb hc hw hL hne hz hl
  obtain ⟨hi,he⟩ := sum_integrable (hm z)
    (fun j => (hc j).1.mul_const ((z-x)^j)) hs (fun p => coeff_series (hf p) hz)
  simp only [integral_mul_const,(hc _).2] at he
  exact ⟨hi,he.unique (coeff_series ha hz)⟩

end CLRT.Singularity

