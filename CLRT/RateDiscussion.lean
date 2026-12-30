module
public import CLRT.RateDiscussionLocal
public import CLRT.RateDiscussionWeights
public import CLRT.ArcSetRelative
public import CLRT.FirstOptimal
public import CLRT.CHJScoreDef

/-! Fixed-radius normal coefficient weights in `sec:rates`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace CLRT.Rates
open FirstOrder

private theorem sample_length {g : ℝ → ℝ} (hg : Arc.LogRate g (1/4)) :
    Tendsto (fun N : ℝ => Real.log (g (Real.sqrt N))/N) atTop (𝓝 (-(1/4))) := by
  unfold Arc.LogRate at hg
  refine (hg.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
  simp only [Function.comp_apply,Real.sq_sqrt hN]


/-- The CHJ comparison following `eq:uniformsharp`. Writing N = R², the
second moment is proportional to N, and both the greatest WAP gain and
the proportional reduction in type II error have log rate −1/4 per unit N. -/
theorem chj_rates (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) (δ : ℝ) :
    let C := CHJ.prior δ
    let w := gaussianPDFReal 0 1
    let g := A C n hα w
    let M := fun R => 1 - CHJ.WAP δ (clrtLevel n hα).1 R
    (∃ κ : ℝ, 0 < κ ∧ ∀ N : ℝ, 0 ≤ N →
      (∫ β, (Real.sqrt N*(Inversion.coefficient C β).1)^2*w β) = κ * N) ∧
    Tendsto (fun N : ℝ => Real.log (g (Real.sqrt N))/N) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun N : ℝ => Real.log (g (Real.sqrt N)/M (Real.sqrt N))/N)
      atTop (𝓝 (-(1/4))) := by
  intro C w g M
  have hi : (∫ β, w β) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have hn : ∀ β, 0 ≤ w β := gaussianPDFReal_nonneg _ _
  obtain ⟨_,_,hg,_⟩ := Upper.theorem_two C n hα ht hn hi
  refine ⟨⟨Floor.kappa C w,Floor.kappa_pos C hn hi,fun N hN => ?_⟩,sample_length hg,
    sample_length (Arc.LogRate.relative (a := 2*zStar hα / Real.sqrt (2*Real.pi))
      hg (by norm_num) ?_ ?_)⟩
  · rw [Floor.coefficient_moment,Real.sq_sqrt hN]
  · exact div_pos (mul_pos zero_lt_two (zStar_spec hα).1) (Real.sqrt_pos.mpr
      (mul_pos zero_lt_two Real.pi_pos))
  · have hm (R : ℝ) : M R = averageError C w (clrtLevel n hα).1 R :=
      (error_eq C hi _ _).symm
    simp_rw [hm]
    exact (chj_limit n hα δ).1

end CLRT.Rates
