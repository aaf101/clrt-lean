module

public import CLRT.OracleScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normal probability expansion for the loss from estimating direction

The moving acceptance interval has two endpoints. Each endpoint
contributes its signed displacement times the density there.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT.Oracle

private def normalIntegral (x : ℝ) := ∫ t in (0:ℝ)..x, gaussianPDFReal 0 1 t

private theorem normalIntegral_deriv (x : ℝ) :
    HasDerivAt normalIntegral (gaussianPDFReal 0 1 x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
    (measurable_gaussianPDFReal _ _).stronglyMeasurable.stronglyMeasurableAtFilter
  unfold gaussianPDFReal
  fun_prop

private theorem normal_reflect (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal]

private theorem miss_endpoints {z : ℝ} (hz : 0 ≤ z) (a : ℝ) :
    FirstOrder.miss z a = normalIntegral (z+a) + normalIntegral (z-a) := by
  have he : normalIntegral (z+a) = ∫ t in (-z-a)..0, gaussianPDFReal 0 1 t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := z+a) (gaussianPDFReal 0 1)
    simpa only [normalIntegral,normal_reflect,neg_zero,neg_add_rev,sub_eq_add_neg,add_comm] using h
  rw [he, normalIntegral, intervalIntegral.integral_add_adjacent_intervals
    (integrable_gaussianPDFReal _ _).intervalIntegrable
    (integrable_gaussianPDFReal _ _).intervalIntegrable,
    ← intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_of_le (neg_le_self hz),
    FirstOrder.miss, integral_Icc_eq_integral_Ioc]
  simp only [gaussianPDFReal_sub,zero_add]

private theorem normal_lipschitz (x y : ℝ) :
    |normalIntegral x - normalIntegral y| ≤ |x-y| := by
  have h (t : ℝ) (_ : t ∈ univ) : ‖gaussianPDFReal 0 1 t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans ?_
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
    · exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (normalIntegral_deriv t).hasDerivWithinAt) h (mem_univ y) (mem_univ x)

/-- `sec:dirproof`. A uniform Lipschitz bound for the moving normal
acceptance probability, valid even when the radius hits zero. -/
theorem miss_lipschitz {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (v a : ℝ) :
    |FirstOrder.miss z v - FirstOrder.miss w a| ≤ 2 * (|z-w| + |v-a|) := by
  rw [miss_endpoints hz,miss_endpoints hw,add_sub_add_comm,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ((normal_lipschitz _ _).trans ?_)
    ((normal_lipschitz _ _).trans ?_))
  · rw [add_sub_add_comm]
    exact abs_add_le _ _
  · rw [sub_sub_sub_comm]
    exact abs_sub _ _

private theorem scaled_normal {ι : Type*} {l : Filter ι} {q x : ι → ℝ} {y δ : ℝ}
    (hq : Tendsto q l atTop) (h₁ : Tendsto (fun i => q i * (x i - y)) l (𝓝 δ)) :
    Tendsto (fun i => q i * (normalIntegral (x i) - normalIntegral y)) l
      (𝓝 (gaussianPDFReal 0 1 y * δ)) := by
  have hx : Tendsto x l (𝓝 y) := by
    have ht := (h₁.div_atTop hq).add_const y
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_div_cancel_left₀ _ hi.ne', sub_add_cancel]
  let D := Function.update (slope normalIntegral y) y (gaussianPDFReal 0 1 y)
  have hd : ContinuousAt D y :=
    continuousAt_update_same.mpr (normalIntegral_deriv y).tendsto_slope
  have hh : Tendsto (fun i => D (x i)) l (𝓝 (gaussianPDFReal 0 1 y)) := by
    simpa only [D,Function.update_self,Function.comp_def] using hd.tendsto.comp hx
  apply (hh.mul h₁).congr'
  refine Eventually.of_forall fun i => ?_
  by_cases he : x i = y
  · simp [he]
  · dsimp only [D]
    rw [Function.update_of_ne he,slope_def_field]
    field_simp [sub_ne_zero.mpr he]

/-- `sec:dirproof`. First-order expansion of a moving normal acceptance
probability on an arbitrary diverging scale. For the directional loss,
`q = b²` and the two displacements come from estimating the direction
and changing the conditional critical radius. -/
theorem miss_expansion {ι : Type*} {l : Filter ι} {q v r : ι → ℝ} {a z dv dr : ℝ}
    (hq : Tendsto q l atTop) (hz : 0 ≤ z) (hr : ∀ᶠ i in l, 0 ≤ r i)
    (hv : Tendsto (fun i => q i * (v i - a)) l (𝓝 dv))
    (ht : Tendsto (fun i => q i * (r i - z)) l (𝓝 dr)) :
    Tendsto (fun i => q i * (FirstOrder.miss (r i) (v i) - FirstOrder.miss z a)) l
      (𝓝 ((gaussianPDFReal 0 1 (z+a) - gaussianPDFReal 0 1 (z-a)) * dv +
        (gaussianPDFReal 0 1 (z+a) + gaussianPDFReal 0 1 (z-a)) * dr)) := by
  have hp : Tendsto (fun i => q i * ((r i + v i) - (z + a))) l (𝓝 (dr + dv)) := by
    simpa only [add_sub_add_comm (r _) _ z a, mul_add] using ht.add hv
  have hm : Tendsto (fun i => q i * ((r i - v i) - (z - a))) l (𝓝 (dr - dv)) := by
    apply (ht.sub hv).congr'
    exact Eventually.of_forall fun i => by ring
  convert ((scaled_normal hq hp).add (scaled_normal hq hm)).congr' (f₂ := fun i =>
    q i * (FirstOrder.miss (r i) (v i) - FirstOrder.miss z a)) ?_ using 2
  · ring
  · filter_upwards [hr] with i hi
    rw [miss_endpoints hi, miss_endpoints hz]
    ring

private theorem moment (m : ℝ) : (∫ x : ℝ, gaussianPDFReal m 1 x * x) = m := by
  have h := integral_id_gaussianReal (μ := m) (v := 1)
  rwa [integral_gaussianReal_eq_integral_smul one_ne_zero] at h

private theorem lead_identity (z a : ℝ) :
    a * (gaussianPDFReal 0 1 (z-a) - gaussianPDFReal 0 1 (z+a)) =
      gaussianPDFReal z 1 a * a - gaussianPDFReal (-z) 1 a * a := by
  rw [← neg_sub a z, normal_reflect, add_comm z a, gaussianPDFReal_sub,
    gaussianPDFReal_add,zero_add,zero_sub]
  ring

private theorem moment_int {m : ℝ} (hm : m ≠ 0) :
    Integrable (fun x : ℝ => gaussianPDFReal m 1 x * x) volume := by
  by_contra h
  exact hm ((moment m).symm.trans (integral_undef h))

/-- `sec:dirproof`. Integrability of the signed Gaussian derivative term
appearing in the directional loss averaged over coefficients. -/
theorem integrable_lead (z : ℝ) :
    Integrable (fun a : ℝ => a * (gaussianPDFReal 0 1 (z-a) - gaussianPDFReal 0 1 (z+a)))
      volume := by
  simp_rw [lead_identity]
  by_cases hz : z = 0
  · simp [hz]
  · exact (moment_int hz).sub (moment_int (neg_ne_zero.mpr hz))

/-- `sec:dirproof`. The integrated leading term is the difference
of the means of two normal distributions with opposite shifts. -/
theorem integral_lead (z : ℝ) :
    (∫ a : ℝ, a * (gaussianPDFReal 0 1 (z-a) - gaussianPDFReal 0 1 (z+a))) = 2 * z := by
  simp_rw [lead_identity]
  by_cases hz : z = 0
  · simp [hz]
  · rw [integral_sub (moment_int hz) (moment_int (neg_ne_zero.mpr hz)), moment, moment]
    ring

end CLRT.Oracle
