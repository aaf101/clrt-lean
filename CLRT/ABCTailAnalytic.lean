module

public import CLRT.ABCGainSide

/-!
# Analyticity of the discarded region in `sec:logproof`

One-sided measurability follows from convergence of the full
integrals. Recover the other sections by Taylor expansion on the
common disk. A local integrable bound then suffices.
-/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology CLRT.Singularity
namespace CLRT.ABC

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {V : Set ℂ}
  {F : X → ℂ → ℂ} {t : ℝ}

private theorem analytic_disc (hV : V ∈ 𝓝 (t:ℂ))
    (ha : ∀ᵐ p ∂μ, AnalyticOnNhd ℂ (F p) V)
    (hi : ∀ᶠ l : ℝ in 𝓝[<] t, Integrable (fun p => F p l) μ)
    {B : X → ℝ} (hb : Integrable B μ) {U : Set ℂ} (hu : U ∈ 𝓝 (t:ℂ))
    (he : ∀ᵐ p ∂μ, ∀ z ∈ U, ‖F p z‖ ≤ B p) :
    AnalyticAt ℂ (fun z => ∫ p, F p z ∂μ) (t:ℂ) ∧
      ∀ᶠ z in 𝓝 (t:ℂ), Integrable (fun p => F p z) μ := by
  classical
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV hu)
  let G := fun p => if AnalyticOnNhd ℂ (F p) V then F p else fun _ => (0:ℂ)
  have hg : ∀ᵐ p ∂μ, G p = F p := ha.mono fun p hp => ite_eq_left hp
  have h₁ (p) : AnalyticOnNhd ℂ (G p) (closedBall (t:ℂ) r) := by
    unfold G
    split
    · exact ‹AnalyticOnNhd ℂ (F p) V›.mono (hs.trans inter_subset_left)
    exact fun _ _ => analyticAt_const
  have hm := measurable_extension (μ := μ) hr h₁ (hi.mono fun l hl =>
    hl.aestronglyMeasurable.congr (hg.mono fun p hp => congrFun hp.symm _))
  let D := ball (t:ℂ) (r/2)
  have hd : D ∈ 𝓝 (t:ℂ) := ball_mem_nhds _ (half_pos hr)
  have hd' : D ⊆ closedBall (t:ℂ) r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  let H := fun z p => if z ∈ D then G p z else (0:ℂ)
  have heq (z) (hz : z ∈ D) : H z =ᵐ[μ] fun p => F p z :=
    hg.mono fun p hp => (ite_eq_left hz).trans (congrFun hp _)
  have hm' (z) : AEStronglyMeasurable (H z) μ := by
    by_cases hz : z ∈ D
    · simpa only [H,hz,ite_true] using hm z (ball_subset_closedBall hz)
    simp only [H,hz,ite_false]
    exact aestronglyMeasurable_const
  have h₂ : AnalyticOnNhd ℂ (fun z => ∫ p, H z p ∂μ) D := by
    refine analytic_integral_on isOpen_ball hm' (fun p => ?_) (fun z hz => ?_)
    · exact ((h₁ p).differentiableOn.mono hd').congr (fun _ hy => ite_eq_left hy)
    refine ⟨B,hb,D,isOpen_ball.mem_nhds hz,?_⟩
    filter_upwards [he,hg] with p hep hgp
    intro y hy
    simpa only [H,hy,ite_true,hgp] using hep y (hs (hd' hy)).2
  refine ⟨(h₂ _ (mem_of_mem_nhds hd)).congr ?_,?_⟩
  · filter_upwards [hd] with z hz
    exact integral_congr_ae (heq z hz)
  filter_upwards [hd,hu] with z hz hz'
  exact hb.mono' ((hm' z).congr (heq z hz)) (he.mono fun p hp => hp z hz')

/-- The only integrability input needed for continuation of a summand
is a common majorant on the complement of its retained set. -/
theorem Part.tails_of_bound (A : Part X) (hV : V ∈ 𝓝 (t:ℂ))
    (ha : ∀ᵐ p ∂A.μ, AnalyticOnNhd ℂ (A.F p) V)
    (he : (∀ᶠ l : ℝ in 𝓝[<] t, Integrable (fun p => A.F p l) A.μ) →
      ∃ B : X → ℝ, IntegrableOn B A.keepᶜ A.μ ∧
        ∃ U ∈ 𝓝 (t:ℂ), ∀ᵐ p ∂A.μ.restrict A.keepᶜ, ∀ z ∈ U, ‖A.F p z‖ ≤ B p) :
    A.Tails t := by
  intro hi
  obtain ⟨B,hb,U,hu,h⟩ := he hi
  obtain ⟨ha',hs⟩ := analytic_disc hV (ae_restrict_of_ae ha)
    (hi.mono fun _ hh => hh.restrict) hb hu h
  exact ⟨ha',(Complex.continuous_ofReal.tendsto t).eventually hs⟩

end CLRT.ABC
