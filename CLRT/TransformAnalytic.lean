module

public import CLRT.AnalyticAverage
public import CLRT.NegativeEndpointDef

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT
open Scale Endpoint

variable {P : ProbabilityMeasure Quadrant} {τ C : ℝ}

/-- Appendix B.1, `lem:exact`. The transform is analytic along any
holomorphic chart for the two square roots. -/
theorem Tcomplex_analytic (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {D : Set ℂ} (ho : IsOpen D) {z w : ℂ → ℂ}
    (hz : DifferentiableOn ℂ z D) (hw : DifferentiableOn ℂ w D) :
    AnalyticOnNhd ℂ (fun x => Tcomplex n P (z x) (w x)) D := by
  refine analytic_integral_on (μ := law n P) (F := fun y => integrand n (z y) (w y))
    ho (fun y => (integrand_integrable n hτ hi _ _).aestronglyMeasurable) ?_ ?_
  · intro p
    unfold integrand
    fun_prop
  intro x hx
  let M := ‖z x‖ + ‖w x‖ + 1
  have hc : ContinuousAt (fun y => ‖z y‖ + ‖w y‖) x :=
    ((hz.continuousOn.continuousAt (ho.mem_nhds hx)).norm).add
      ((hw.continuousOn.continuousAt (ho.mem_nhds hx)).norm)
  have hM : ∀ᶠ y in 𝓝 x, ‖z y‖ + ‖w y‖ < M :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨_, exp_integrable n hτ hi M, _, hM, ?_⟩
  filter_upwards [coord_ae n P 0, coord_ae n P 1] with p h₀ h₁
  intro y hy
  exact (integrand_bound n _ _ h₀ h₁).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hy) (R_nonneg _)))

/-- Local holomorphic graphs over the first square root allow
continuation without assuming the entire sheet is a single graph. -/
def LocalGraphs (S : Set (ℂ × ℂ)) : Prop :=
  ∀ p : S, ∃ f : ℂ → ℂ, AnalyticAt ℂ f p.val.1 ∧
    ∀ᶠ y : S in 𝓝 p, f y.val.1 = y.val.2

private theorem isolated_on_graph (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {S : Set (ℂ × ℂ)} (hg : LocalGraphs S) (p : S) :
    (∀ᶠ y : S in 𝓝 p, Tcomplex n P y.val.1 y.val.2 = 0) ∨
    ∀ᶠ y : S in 𝓝[≠] p, Tcomplex n P y.val.1 y.val.2 ≠ 0 := by
  obtain ⟨f,hf,hg'⟩ := hg p
  obtain ⟨r,hr,ha⟩ := hf.exists_ball_analyticOnNhd
  have han : AnalyticAt ℂ (fun z => Tcomplex n P z (f z)) p.val.1 :=
    Tcomplex_analytic n hτ hi Metric.isOpen_ball differentiableOn_id
      ha.differentiableOn _ (Metric.mem_ball_self hr)
  have hc : Continuous (fun y : S => y.val.1) := continuous_fst.comp continuous_subtypeVal
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h|h
  · left
    filter_upwards [hg', hc.continuousAt.eventually h] with y hy he
    rwa [← hy]
  right
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [hg', hc.continuousAt.eventually h] with y hy he
  intro hne
  rw [← hy]
  apply he
  intro heq
  have hx : y.val.1 = p.val.1 := heq
  exact hne (Subtype.ext (Prod.ext hx (hy.symm.trans ((congrArg f hx).trans hg'.self_of_nhds))))

/-- Identity theorem on the connected, locally defined calibration
graphs of `lem:exact`. A zero with other zeros clustering at it suffices. -/
theorem Tcomplex_continue (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {S : Set (ℂ × ℂ)} (hs : IsPreconnected S) (hg : LocalGraphs S)
    (p : S) (h₀ : ∃ᶠ y : S in 𝓝[≠] p, Tcomplex n P y.val.1 y.val.2 = 0) :
    ∀ y ∈ S, Tcomplex n P y.1 y.2 = 0 := by
  let W := {x : S | ∀ᶠ y : S in 𝓝 x, Tcomplex n P y.val.1 y.val.2 = 0}
  have := isPreconnected_iff_preconnectedSpace.mp hs
  have hp : p ∈ W := (isolated_on_graph n hτ hi hg p).resolve_right h₀
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ∀ᶠ y : S in 𝓝 x, Tcomplex n P y.val.1 y.val.2 = 0 from hx).eventually_nhds
  have hco : IsOpen Wᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hz := (isolated_on_graph n hτ hi hg x).resolve_left hx
    rw [eventually_nhdsWithin_iff] at hz
    refine hz.mono fun y hy => ?_
    by_cases h : y = x
    · exact h.symm ▸ hx
    intro hw
    unfold W at hw
    exact hy h (show ∀ᶠ u : S in 𝓝 y, Tcomplex n P u.val.1 u.val.2 = 0 from hw).self_of_nhds
  have hw : IsClopen W := ⟨isOpen_compl_iff.mp hco, ho⟩
  have hu := hw.eq_univ ⟨p,hp⟩
  intro y hy
  have hm : (⟨y,hy⟩ : S) ∈ W := by rw [hu]; exact mem_univ _
  exact (show ∀ᶠ u : S in 𝓝 (⟨y,hy⟩ : S), Tcomplex n P u.val.1 u.val.2 = 0 from hm).self_of_nhds

end CLRT
