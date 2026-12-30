module

public import CLRT.ABCAmplitudeDefs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform amplitude and derivative bounds, and positivity near zero
for the decomposition in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Volterra

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε d v : ℝ}

/-- `eq:ABC`. The amplitude and its first derivative in the real angular
argument admit a common bound uniform in the scale and offset. -/
theorem A_bound (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ V, ∀ ξ ∈ Icc (0:ℝ) d, ∀ x ∈ Icc (0:ℝ) v,
      ‖A s w z ξ x‖ ≤ K ∧ DifferentiableAt ℝ (A s w z ξ) x ∧
        ‖deriv (A s w z ξ) x‖ ≤ K := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨R,hR,hR'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  obtain ⟨B,hB,hb⟩ := hw.growth
  obtain ⟨K,hK,hk⟩ := Kummer.amplitude_bound ε R B (hv.trans hR)
    ((lt_div_iff₀ hp).mp hR') hB.le
  refine ⟨max K (K/(R-v)), hK.trans_le (le_max_left _ _),?_⟩
  intro z hz ξ hξ x hx
  let g := Kummer.amplitude (s z) (fun m => w z m ξ)
  have hg : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R) ∧
      ∀ y ∈ closedBall (0:ℂ) R, ‖g y‖ ≤ K :=
    hk _ _ (h.small z hz).le (fun m => hb z hz m ξ hξ)
  have hm : closedBall (x:ℂ) (R-v) ⊆ closedBall (0:ℂ) R := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right,Complex.norm_of_nonneg hx.1]
    linarith [hx.2]
  have hd : HasDerivAt (A s w z ξ) (deriv g x) x :=
    (hg.1 _ (hm (mem_closedBall_self (sub_nonneg.mpr hR.le)))).differentiableAt.hasDerivAt.comp_ofReal
  refine ⟨(hg.2 _ (hm (mem_closedBall_self (sub_nonneg.mpr hR.le)))).trans (le_max_left _ _),
    hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hR)
    (hg.1.differentiableOn.diffContOnCl_ball hm)
    (fun _ hy => hg.2 _ (hm (sphere_subset_closedBall hy)))).trans (le_max_right _ _)

/-- `eq:ABC`. The positive part of the offset interval can be fixed
independently of the real scale and the angular argument, on one
open neighborhood of the full scale interval. -/
theorem A_positive (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hd : 0 < d) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ scales L ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
      ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ δ < d ∧
        ∀ z : ℝ, (z:ℂ) ∈ U → ∀ ξ ∈ Icc (0:ℝ) δ, ∀ x ∈ Icc (0:ℝ) v,
          b ≤ (A s w z ξ x).re := by
  obtain ⟨U,ho,hu,hc,hs⟩ := shrink_scales h.opened h.contains
  have hA : ContinuousOn (fun p : (ℂ × ℝ) × ℝ => (A s w p.1.1 p.1.2 p.2).re)
      ((closure U ×ˢ Icc (0:ℝ) d) ×ˢ Icc (0:ℝ) v) :=
    Complex.continuous_re.comp_continuousOn ((A_continuous h hw hv he).mono
      (Set.prod_mono (Set.prod_mono hs Subset.rfl) Subset.rfl))
  have hb : 0 < (1-v)/2 := half_pos (sub_pos.mpr (Kummer.amplitude_radius hv he))
  have hi := ((hc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous hA
  obtain ⟨r,hr,ht⟩ := Metric.uniformContinuousOn_iff.mp hi _ hb
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hd hr)
  refine ⟨U,ho,hu,hc,hs,(1-v)/2,δ,hb,hδ,(lt_min_iff.mp hδ').1,?_⟩
  intro z hz ξ hξ x hx
  have hz' := subset_closure hz
  have he₀ := A_zero_lower h hw hv he (hs hz') hx
  have hξd : ξ ≤ d := hξ.2.trans (lt_min_iff.mp hδ').1.le
  have hdist := ht (((z:ℂ),0),x) ⟨⟨hz',left_mem_Icc.mpr hd.le⟩,hx⟩
    (((z:ℂ),ξ),x) ⟨⟨hz',hξ.1,hξd⟩,hx⟩ (by
      simp only [Prod.dist_eq,dist_self,dist_zero_left,Real.norm_of_nonneg hξ.1,
        max_eq_right hξ.1,max_eq_left hξ.1]
      exact hξ.2.trans_lt (lt_min_iff.mp hδ').2)
  rw [Real.dist_eq] at hdist
  dsimp only at hdist
  linarith [(le_abs_self _).trans_lt hdist]

end CLRT.Volterra
