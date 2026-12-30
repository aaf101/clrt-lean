module

public import CLRT.BoundedKernelGrowth
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT
open Scale (Quadrant prior G Z)

variable {τ C : ℝ} {P : ProbabilityMeasure Quadrant}

theorem integrable_G
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C) :
    Integrable (G τ) (P : Measure Quadrant) := by
  have hc : Continuous (G τ) := by unfold G; fun_prop
  exact ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩

theorem integral_G_le (hC : 0 ≤ C)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C) :
    (∫ x, G τ x ∂(P : Measure Quadrant)) ≤ C := by
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal
    (integrable_G hi) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact hi

namespace BoundedKernel

private theorem raw_integrable (n : ℕ) (hτ : 0 < τ)
    (hi : Integrable (G τ) (P : Measure Quadrant)) (y : Data) :
    Integrable (raw n y) (P : Measure Quadrant) := by
  have hc : Continuous (raw n y) := (raw_cont n).comp
    (show Continuous (fun x : Quadrant => (y,x)) by fun_prop)
  apply ((integrable_const (1:ℝ)).add (hi.const_mul (majorant τ y))).mono'
    hc.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h := raw_sq n hτ y x
  nlinarith [sq_abs (raw n y x), sq_nonneg (|raw n y x| - 1)]

private def damp (ε x : ℝ) := x / (1 + ε * |x|)

private theorem damp_cont {ε : ℝ} (hε : 0 < ε) : Continuous (damp ε) := by
  unfold damp
  exact continuous_id.div (continuous_const.add (continuous_const.mul continuous_id.abs))
    (fun x => by positivity)

private theorem damp_bound {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ‖damp ε x‖ ≤ 1 / ε := by
  rw [Real.norm_eq_abs, damp, abs_div, abs_of_pos (by positivity : 0 < 1+ε*|x|)]
  field_simp
  linarith

private theorem damp_error {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖x - damp ε x‖ ≤ ε * x^2 := by
  have hd : 1 ≤ 1+ε*|x| := le_add_of_nonneg_right (by positivity)
  have he : x - damp ε x = x * ε * |x| / (1 + ε*|x|) := by
    unfold damp
    field_simp
    ring
  rw [Real.norm_eq_abs, he, abs_div, abs_of_pos (zero_lt_one.trans_le hd), abs_mul,
    abs_mul, abs_of_pos hε, abs_abs, mul_right_comm, ← sq, sq_abs, mul_comm]
  exact div_le_self (by positivity) hd

private theorem integral_error (n : ℕ) (hτ : 0 < τ)
    (hi : Integrable (G τ) (P : Measure Quadrant)) (y : Data) {ε : ℝ} (hε : 0 < ε) :
    dist (∫ x, raw n y x ∂(P : Measure Quadrant))
      (∫ x, damp ε (raw n y x) ∂(P : Measure Quadrant)) ≤
      ε * majorant τ y * ∫ x, G τ x ∂(P : Measure Quadrant) := by
  have hc : Continuous (raw n y) := (raw_cont n).comp
    (show Continuous (fun x : Quadrant => (y,x)) by fun_prop)
  have hu : Integrable (fun x => damp ε (raw n y x)) (P : Measure Quadrant) :=
    Integrable.of_bound ((damp_cont hε).comp hc).aestronglyMeasurable (1 / ε)
      (ae_of_all _ fun _ => damp_bound hε _)
  rw [dist_eq_norm, ← integral_sub (raw_integrable n hτ hi y) hu,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hi.const_mul _) (ae_of_all _ fun x => ?_))
  dsimp only
  rw [mul_assoc]
  exact (damp_error hε _).trans (mul_le_mul_of_nonneg_left (raw_sq n hτ y x) hε.le)

variable {ι : Type*} {L : Filter ι} {Y : ι → Data} {y : Data}
    {ν : ι → ProbabilityMeasure Quadrant}

private theorem dirac_prod_integral (f : Data × Quadrant → ℝ) (hf : Continuous f)
    (y : Data) (P : ProbabilityMeasure Quadrant) :
    (∫ u, f u ∂((diracProba y).prod P : Measure (Data × Quadrant))) =
      ∫ x, f (y,x) ∂(P : Measure Quadrant) := by
  rw [ProbabilityMeasure.toMeasure_prod]
  change (∫ u, f u ∂(Measure.dirac y).prod (P : Measure Quadrant)) = _
  rw [Measure.dirac_prod, integral_map (by fun_prop) hf.aestronglyMeasurable]

private theorem damp_tendsto (n : ℕ) (hν : Tendsto ν L (𝓝 P)) (hy : Tendsto Y L (𝓝 y))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => ∫ x, damp ε (raw n (Y j) x) ∂(ν j : Measure Quadrant)) L
      (𝓝 (∫ x, damp ε (raw n y x) ∂(P : Measure Quadrant))) := by
  have h₁ := (continuous_diracProba.tendsto y).comp hy
  have h₂ := (ProbabilityMeasure.continuous_prod.tendsto (diracProba y,P)).comp
    (h₁.prodMk_nhds hν)
  let f (u : Data × Quadrant) := damp ε (raw n u.1 u.2)
  have hf : Continuous f := (damp_cont hε).comp (raw_cont n)
  have hl := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le (1/ε) hf
    (fun _ => damp_bound hε _) h₂
  simpa only [Function.comp_def, dirac_prod_integral f hf, f] using hl

private theorem damp_uniform (n : ℕ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hi : Integrable (G τ) (P : Measure Quadrant))
    (hb : (∫ x, G τ x ∂(P : Measure Quadrant)) ≤ C)
    {u : Data} (hu : majorant τ u * C ≤ majorant τ y * C + 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let ε := δ / (4 * (majorant τ y * C + 1))
    dist (∫ x, raw n u x ∂(P : Measure Quadrant))
      (∫ x, damp ε (raw n u x) ∂(P : Measure Quadrant)) ≤ δ/4 := by
  intro ε
  have hM := majorant_nonneg τ y
  have hε : 0 < ε := by unfold ε; positivity
  apply (integral_error n hτ hi u hε).trans
  rw [mul_assoc]
  have h := (mul_le_mul_of_nonneg_left hb (majorant_nonneg τ u)).trans hu
  apply (mul_le_mul_of_nonneg_left h hε.le).trans
  exact le_of_eq (by unfold ε; field_simp)

/-- Appendix B.2, `sec:escape`. The mixture kernel is jointly continuous
for varying observations and weakly converging priors with a common
Gaussian moment bound. Damping the integrand gives a bounded continuous
function on the product. Its error is controlled by the second moment. -/
theorem raw_tendsto (n : ℕ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hν : Tendsto ν L (𝓝 P)) (hy : Tendsto Y L (𝓝 y))
    (hi : Integrable (G τ) (P : Measure Quadrant))
    (hb : (∫ x, G τ x ∂(P : Measure Quadrant)) ≤ C)
    (hiν : ∀ j, Integrable (G τ) (ν j : Measure Quadrant))
    (hbν : ∀ j, (∫ x, G τ x ∂(ν j : Measure Quadrant)) ≤ C) :
    Tendsto (fun j => ∫ x, raw n (Y j) x ∂(ν j : Measure Quadrant)) L
      (𝓝 (∫ x, raw n y x ∂(P : Measure Quadrant))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / (4 * (majorant τ y * C + 1))
  have hM := majorant_nonneg τ y
  have hε : 0 < ε := by unfold ε; positivity
  have ht := Metric.tendsto_nhds.mp (damp_tendsto n hν hy hε) (δ/2) (half_pos hδ)
  have hm := (((majorant_cont τ).tendsto y).comp hy).mul_const C
  filter_upwards [ht, hm.eventually (gt_mem_nhds (lt_add_one _))] with j hj hU
  have hl := damp_uniform (y := y) (u := Y j) n hτ hC (hiν j) (hbν j) hU.le hδ
  have hr := damp_uniform (y := y) (u := y) n hτ hC hi hb (le_add_of_nonneg_right zero_le_one) hδ
  dsimp only at hl hr
  rw [dist_comm] at hr
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hl hj) hr).trans_eq
      (by ring : δ / 4 + δ / 2 + δ / 4 = δ))

end BoundedKernel
open BoundedKernel

/-- Integrability including the axis in `eq:taylor-real`. -/
theorem extKernel_integrable (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (p : Data) : Integrable (extKernel n p) (P : Measure Quadrant) :=
  raw_integrable n hτ (integrable_G hi) (shape p)

/-- Continuity of the limiting likelihood average in Appendix B.2,
`sec:escape`. -/
theorem extKernel_continuousAt (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {p : Data} (hq : 0 < p.1.1) :
    ContinuousAt (fun y => ∫ x, extKernel n y x ∂(P : Measure Quadrant)) p := by
  let C' := max C 0
  have hC : 0 ≤ C' := le_max_right _ _
  have h := integral_G_le hC (hi.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  exact raw_tendsto n hτ hC (tendsto_const_nhds (x := P)) (shape_cont hq)
    (integrable_G hi) h (fun _ => integrable_G hi) (fun _ => h)

/-- Appendix B.2, `sec:escape`. Joint convergence allows observations
to vary along the weakly convergent subsequence of finite priors. -/
theorem extKernel_tendsto (n : ℕ) {μ : ℕ → FinitePrior Alt}
    (hτ : 0 < τ) (hb : ∀ j, Z τ (μ j) ≤ C)
    (hl : Tendsto (prior ∘ μ) atTop (𝓝 P))
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {p : Data} (hq : 0 < p.1.1) {y : ℕ → Data} (hy : Tendsto y atTop (𝓝 p)) :
    Tendsto (fun j => ∫ x, extKernel n (y j) x ∂(prior (μ j) : Measure Quadrant)) atTop
      (𝓝 (∫ x, extKernel n p x ∂(P : Measure Quadrant))) := by
  have hC := (Scale.Z_pos τ (μ 0)).le.trans (hb 0)
  refine raw_tendsto (Y := shape ∘ y) n hτ hC hl ((shape_cont hq).tendsto.comp hy)
    (integrable_G hi) (integral_G_le hC hi) (fun _ => Scale.prior_integrable _ _) ?_
  intro j
  rw [Function.comp_apply, Scale.prior_integral]
  exact hb j

/-- Local uniform control for the two-box argument in `sec:escape`.
Any prescribed neighborhood of the limiting value contains the prior
averages for every observation in a fixed neighborhood of p and every
sufficiently large index. -/
theorem extKernel_joint (n : ℕ) {μ : ℕ → FinitePrior Alt}
    (hτ : 0 < τ) (hb : ∀ j, Z τ (μ j) ≤ C)
    (hl : Tendsto (prior ∘ μ) atTop (𝓝 P))
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {p : Data} (hq : 0 < p.1.1) :
    Tendsto (fun z : ℕ × Data => ∫ x, extKernel n z.2 x ∂(prior (μ z.1) : Measure Quadrant))
      (atTop ×ˢ 𝓝 p) (𝓝 (∫ x, extKernel n p x ∂(P : Measure Quadrant))) := by
  have hC := (Scale.Z_pos τ (μ 0)).le.trans (hb 0)
  refine raw_tendsto n hτ hC (hl.comp tendsto_fst) ((shape_cont hq).tendsto.comp tendsto_snd)
    (integrable_G hi) (integral_G_le hC hi) (fun _ => Scale.prior_integrable _ _) ?_
  intro j
  simp only [Function.comp_apply, Scale.prior_integral]
  exact hb j.1

end CLRT
