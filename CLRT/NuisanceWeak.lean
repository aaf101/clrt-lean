module
public import CLRT.NuisanceSequence
import all CLRT.NuisanceAngle
import all CLRT.NuisanceSequence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weak limit and the inverse third moment of b/A in eq:inverse. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.Nuisance
open Scale

variable {k : ℕ} {τ A C : ℝ} (i : Fin k) (μ : FinitePrior Alt)

/-- Standardized nuisance mean b/A under the derivative weights Π. -/
def scaledLaw (hA : 0 < A) : ProbabilityMeasure ℝ :=
  ⟨∑ x : μ.indices, ENNReal.ofReal (derivativeWeight i A μ x) •
    Measure.dirac (x.val.b / A), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg i μ hA x),
      derivativeWeight_total _ hA _, ENNReal.ofReal_one]⟩

def Y (τ v : ℝ) := τ⁻¹ * Real.sqrt (1-v)

theorem continuous_Y (τ : ℝ) : Continuous (Y τ) := by unfold Y; fun_prop

private theorem integrals (hA : 0 < A) (τ : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂(scaledLaw i μ hA : Measure ℝ)) -
      (∫ y, f y ∂((angularLaw i μ hA).map (Y τ) : Measure ℝ)) =
      ∑ x : μ.indices, derivativeWeight i A μ x * (f (x.val.b / A) - f (Y τ (angle x))) := by
  have hi : Integrable f (scaledLaw i μ hA : Measure ℝ) :=
    integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hj : Integrable (fun x => f (Y τ x)) (angularLaw i μ hA : Measure ℝ) :=
    integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_Y τ).measurable.aemeasurable hf.aestronglyMeasurable]
  have h1 := integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)
  have h2 := integral_finsetSum_measure (integrable_finsetSum_measure.mp hj)
  refine (congrArg₂ (·-·) h1 h2).trans ?_
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_smul_measure, integral_dirac, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (weight_nonneg i μ hA x),smul_eq_mul,smul_eq_mul,mul_sub]

theorem scaled_distance (hA : 0 < A) (τ : ℝ) (x : Alt) :
    dist (x.b/A) (Y τ (angle x)) ≤ |radius x/A - 1/τ| := by
  have hr := radius_pos x
  have hb : x.b ≤ radius x := by
    apply le_of_sq_le_sq _ hr.le
    rw [radius,Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [Y,angle_root,Real.dist_eq,one_div,show x.b/A - τ⁻¹ * (x.b/radius x) =
      (radius x/A-τ⁻¹)*(x.b/radius x) by field_simp,
    abs_mul,abs_of_nonneg (div_nonneg x.hb hr.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hr).mpr hb)

private theorem expectation_bound (hA : 0 < A) (τ : ℝ) {D δ : ℝ} (hδ : 0 < δ)
    (f : ℝ → ℝ) (hf : ∀ x y, dist (f x) (f y) ≤ D) {L : ℝ≥0} (hL : LipschitzWith L f) :
    dist (∫ y, f y ∂(scaledLaw i μ hA : Measure ℝ))
      (∫ y, f y ∂((angularLaw i μ hA).map (Y τ) : Measure ℝ)) ≤
    L * δ + D * ∑ x : μ.indices with δ ≤ |radius x.val/A - 1/τ|, derivativeWeight i A μ x := by
  rw [Real.dist_eq, integrals i μ hA τ f hL.continuous.measurable]
  have hD := (dist_nonneg (x:=f 0) (y:=f 0)).trans (hf 0 0)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x : μ.indices, (↑L*δ*derivativeWeight i A μ x +
         D * (if δ ≤ |radius x.val/A-1/τ| then derivativeWeight i A μ x else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      have hw := weight_nonneg i μ hA x
      rw [abs_mul,abs_of_nonneg hw,← Real.dist_eq,mul_comm]
      split
      · exact (mul_le_mul_of_nonneg_right (hf _ _) hw).trans
          (le_add_of_nonneg_left (by positivity))
      rename_i hn
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right ((hL.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left ((scaled_distance hA τ x).trans (le_of_not_ge hn))
          (by positivity))) hw
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,derivativeWeight_total i hA,
        mul_one,Finset.sum_filter]

variable {A : ℕ → ℝ} {μs : ℕ → FinitePrior Alt}

/-- Equation (inverse). Under Π radial concentration and weak convergence of v
imply weak convergence of the actual nuisance coordinate b/A to τ⁻¹√(1−v). -/
theorem scaledLaw_tendsto (hτ : 0 < τ) (ha : Tendsto A atTop atTop) (hp : ∀ j, 0 < A j)
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ (k+4) ≤
      N i (A j) (μs j)) {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν)) :
    Tendsto (fun j => scaledLaw i (μs j) (hp j)) atTop (𝓝 (ν.map (Y τ))) := by
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl (continuous_Y τ)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨D,hD⟩ ⟨L,hL⟩
  have hd := (dist_nonneg (x:=f 0) (y:=f 0)).trans (hD 0 0)
  have hg := tendsto_iff_forall_lipschitz_integral_tendsto.mp he f ⟨D,hD⟩ ⟨L,hL⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/4)/(L+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : ↑L*δ ≤ ε/4 := by
    calc
      _ ≤ (↑L+1)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε/4 := mul_div_cancel₀ _ (by positivity)
  have hh := Real.tendsto_exp_atBot.comp
    (((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp ha).const_mul_atTop_of_neg
      (show -(τ*δ^2/4) < 0 by exact neg_neg_of_pos (by positivity)))
  have hs := (hh.const_mul D).eventually (gt_mem_nhds (show D*0 < ε/4 by
    rw [mul_zero]; positivity))
  filter_upwards [hN,ha.eventually (concentration i hτ hδ),hs,
    Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε)] with j hn hc ht h
  refine lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add ?_ h |>.trans_eq
    (show ε/2+ε/2 = ε from add_halves _))
  apply (expectation_bound i (μs j) (hp j) τ hδ f hD hL).trans_lt
  have hq := hc _ hn (Finset.univ.filter fun x : (μs j).indices =>
      δ ≤ |radius x.val/A j-1/τ|) (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine (add_le_add hb (mul_le_mul_of_nonneg_left hq hd)).trans_lt ?_
  change D * Real.exp (-(τ*δ^2/4) * A j ^ 2) < ε/4 at ht
  linarith

end CLRT.Nuisance

