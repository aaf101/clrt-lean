module

public import CLRT.TransformAnalytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff

namespace CLRT

private theorem vertical_id {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (h : AnalyticAt ℂ F p) :
    deriv (fun w => F (p.1,w)) p.2 = fderiv ℂ F p (0,1) := by
  have h' : HasDerivAt (fun w : ℂ => (p.1,w)) (0, (1:ℂ)) p.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2).hasDerivAt
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2 h' rfl).deriv

private theorem graph_injective (L : ℂ × ℂ →L[ℂ] ℂ) (h : L (0,1) ≠ 0) :
    Function.Injective ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod L).toLinearMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  change (p.1,L p) = (0,0) at hp
  have h₁ : p.1 = 0 := congrArg Prod.fst hp
  have h₂ : L p = 0 := congrArg Prod.snd hp
  have he : p = p.2 • ((0,1) : ℂ × ℂ) := Prod.ext
    (by simp [h₁]) (by simp)
  rw [he, map_smul, smul_eq_mul] at h₂
  exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right h)

/-- `lem:exact`. A regular point of a holomorphic level set belongs
to a unique local analytic graph over the first coordinate. -/
theorem implicit_graph {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (h : AnalyticAt ℂ F p) (hv : deriv (fun w => F (p.1,w)) p.2 ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f p.1 ∧ f p.1 = p.2 ∧
      (∀ᶠ z in 𝓝 p.1, F (z,f z) = F p) ∧
      (∀ᶠ y in 𝓝 p, F y = F p → f y.1 = y.2) := by
  rw [vertical_id h] at hv
  let L := fderiv ℂ F p
  let H := fun y : ℂ × ℂ => (y.1,F y)
  let D := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod L
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap
    (graph_injective L hv)).toContinuousLinearEquiv
  have hd : HasFDerivAt H (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) p :=
    hasFDerivAt_fst.prodMk h.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω H p := (analyticAt_fst.prod h).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let J := hc.localInverse hd hn
  have hJ : AnalyticAt ℂ J (H p) := (hc.to_localInverse hd hn).analyticAt
  have hL : ∀ᶠ y in 𝓝 p, J (H y) = y := (hc.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hR : ∀ᶠ y in 𝓝 (H p), H (J y) = y := (hc.hasStrictFDerivAt hd hn).eventually_right_inverse
  let s (z : ℂ) := (z,F p)
  have hs : AnalyticAt ℂ s p.1 := analyticAt_id.prod analyticAt_const
  have hJs : AnalyticAt ℂ (J ∘ s) p.1 := hJ.comp_of_eq hs rfl
  refine ⟨fun z => (J (s z)).2, analyticAt_snd.comp hJs, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd hL.self_of_nhds
  · filter_upwards [hs.continuousAt.eventually hR] with z hz
    have hf : (J (s z)).1 = z := congrArg Prod.fst hz
    have hg : F (J (s z)) = F p := congrArg Prod.snd hz
    exact (congrArg F (show (z,(J (s z)).2) = J (s z) from
      Prod.ext hf.symm rfl)).trans hg
  · filter_upwards [hL] with y hy
    intro he
    have hu : s y.1 = H y := Prod.ext rfl he.symm
    exact congrArg Prod.snd ((congrArg J hu).trans hy)

/-- Appendix B.1, `lem:exact`. Any subset of a regular holomorphic
level admits the charts required by the identity theorem. The points
outside S may include other branches and singular points. -/
theorem localGraphs_of_regular {S : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℂ} {b : ℂ}
    (h : AnalyticOnNhd ℂ F S) (hl : ∀ p ∈ S, F p = b)
    (hv : ∀ p ∈ S, deriv (fun w => F (p.1,w)) p.2 ≠ 0) :
    LocalGraphs S := by
  intro p
  obtain ⟨f,hf,_,_,hu⟩ := implicit_graph (h _ p.property) (hv _ p.property)
  refine ⟨f,hf,?_⟩
  have hv' : ContinuousAt (fun y : S => y.val) p := continuous_subtypeVal.continuousAt
  filter_upwards [hv'.eventually hu] with y hy
  exact hy ((hl _ y.property).trans (hl _ p.property).symm)

end CLRT
