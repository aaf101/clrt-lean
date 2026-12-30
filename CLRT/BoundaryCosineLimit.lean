module

public import CLRT.BoundaryCosine
public import CLRT.BoundaryCosineT

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
namespace CLRT
open Scale (Quadrant G)

private def cosWeight (n : ℕ) (c X r : ℝ) (x : Quadrant) (u : Fin (n+2) → ℝ) : ℝ :=
  ((u 0)^2 * Real.sinc ((x.1:ℝ) * (r * u 0)/2)^2) *
    Real.cos ((x.2:ℝ) * Real.sqrt c * u 0) *
    Real.exp (Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2) * Real.sqrt X * u 1)

private def cosMean (n : ℕ) (c X r : ℝ) (x : Quadrant) : ℝ :=
  ∫ u, cosWeight n c X r x u ∂directions (n+2)

private theorem weight_bound (n : ℕ) (c X r : ℝ) (x : Quadrant) :
    ∀ᵐ u ∂directions (n+2), ‖cosWeight n c X r x u‖ ≤
      Real.exp (Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2) * Real.sqrt X) := by
  have h (i : Fin (n+2)) : ∀ᵐ u ∂directions (n+2), (u i)^2 ≤ 1 := by
    filter_upwards [directions_unit i] with u hu
    exact (Finset.single_le_sum (f := fun j => u j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hu
  filter_upwards [h 0, h 1] with u h₀ h₁
  unfold cosWeight
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_pow, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans
  · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (by nlinarith))
  apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (Real.abs_sinc_le_one _))).trans h₀

private theorem weight_measurable (n : ℕ) (c X r : ℝ) :
    Measurable (fun y : Quadrant × (Fin (n+2) → ℝ) => cosWeight n c X r y.1 y.2) := by
  have hs := Real.continuous_sinc
  exact Continuous.measurable (by unfold cosWeight; fun_prop)

private theorem mean_cont (n : ℕ) (c X : ℝ) (x : Quadrant) :
    Continuous (fun r => cosMean n c X r x) := by
  have hs := Real.continuous_sinc
  apply continuous_iff_continuousAt.mpr
  intro r
  exact continuousAt_of_dominated (F := fun t => cosWeight n c X t x)
    (Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by unfold cosWeight; fun_prop))
    (Eventually.of_forall fun t => weight_bound n c X t x) (integrable_const _)
    (ae_of_all _ fun u => by unfold cosWeight; fun_prop)

private theorem mean_bound (n : ℕ) (c X r : ℝ) (x : Quadrant) {τ : ℝ}
    (hτ : 0 < τ) (hX : 0 ≤ X) :
    ‖cosMean n c X r x‖ ≤ Real.exp (X / (2*τ)) * G τ x := by
  have h := norm_integral_le_of_norm_le_const (weight_bound n c X r x)
  rw [probReal_univ, mul_one] at h
  refine h.trans ?_
  rw [G, ← Real.exp_add, Real.exp_le_exp]
  let R := Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2)
  have hR : (x.1:ℝ)^2 + (x.2:ℝ)^2 = R^2 := (Real.sq_sqrt (by positivity)).symm
  change R * _ ≤ _ + _
  rw [hR]
  field_simp
  nlinarith only [sq_nonneg (τ*R - Real.sqrt X), Real.sq_sqrt hX]

private theorem mixed_cont (n : ℕ) (P : ProbabilityMeasure Quadrant) (c X : ℝ)
    {τ C : ℝ} (hτ : 0 < τ) (hX : 0 ≤ X)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C) :
    Continuous (fun r => ∫ x, cosMean n c X r x ∂(P : Measure Quadrant)) := by
  have hc : Continuous (G τ) := by unfold G; fun_prop
  have hg : Integrable (G τ) (P : Measure Quadrant) :=
    ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  apply continuous_iff_continuousAt.mpr
  intro r
  apply continuousAt_of_dominated (bound := fun x => Real.exp (X / (2*τ)) * G τ x)
  · refine Eventually.of_forall fun t => ?_
    exact ((weight_measurable n c X t).stronglyMeasurable.integral_prod_right'
      (ν := directions (n+2))).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun x => mean_bound n c X t x hτ hX
  · exact hg.const_mul _
  · exact ae_of_all _ fun x => (mean_cont n c X x).continuousAt

private theorem mixed_identity (n : ℕ) (P : ProbabilityMeasure Quadrant)
    (c q r : ℝ) (hc : 0 < c) (hX : 0 ≤ q + c) :
    (∫ x, (boundaryB (n+2) x.1 x.2 (q+c-r^2) (Real.sqrt c*r) q -
      boundaryB (n+2) x.1 x.2 (q+c) 0 q) ∂(P : Measure Quadrant)) =
      -r^2 / 2 * (∫ x, cosMean n c (q+c) r x ∂(P : Measure Quadrant)) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [boundary_cosine n _ _ q c r hc.le hX, cosMean, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only [cosWeight]
  ring

/-- Appendix B.2 of `sec:escape`. If the limiting mixture is constant on
the indicated portion of the acceptance boundary, its spherical transform
in `lem:exact` vanishes. Only the positive half of the rim is needed.
The same dominating function works at zero and for all positive r. -/
theorem Tzero_of_boundary (n : ℕ) {P : ProbabilityMeasure Quadrant} {τ C ξ q c : ℝ}
    (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (hξ : 0 ≤ ξ) (hq : ξ < q) (hc : 0 < c)
    (hzero : ∀ r : ℝ, 0 < r → r^2 < q-ξ →
      (∫ x, (boundaryB (n+2) x.1 x.2 (q+c-r^2) (Real.sqrt c*r) q -
        boundaryB (n+2) x.1 x.2 (q+c) 0 q) ∂(P : Measure Quadrant)) = 0) :
    Tzero n P c (q+c) = 0 := by
  have hX : 0 ≤ q + c := by linarith
  have lim := ((mixed_cont n P c (q+c) hτ hX hi).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hz : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ x, cosMean n c (q+c) r x ∂(P : Measure Quadrant)) = 0 := by
    have hs : ContinuousAt (fun r : ℝ => r^2) 0 := by fun_prop
    have he := hs.eventually (gt_mem_nhds (show (0:ℝ)^2 < q-ξ by nlinarith))
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with r hr hr'
    have hp : 0 < r := hr
    have hf := hzero r hp hr'
    rw [mixed_identity n P c q r hc hX] at hf
    exact (mul_eq_zero.mp hf).resolve_left
      (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp.ne')) two_ne_zero)
  have h := tendsto_nhds_unique_of_eventuallyEq lim (tendsto_const_nhds (x := 0)) hz
  simpa only [Tzero, cosMean, cosWeight, zero_mul, mul_zero, zero_div, Real.sinc_zero,
    one_pow, mul_one] using h

end CLRT
