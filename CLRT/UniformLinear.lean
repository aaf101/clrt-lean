module

public import CLRT.MovingRoot
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# A common disk for the calibration perturbation

Appendix B.1, `lem:exact`. A compact family of functions with a regular
zero at the origin admits one common linearization estimate. Joint
continuity of the first derivatives suffices.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology

namespace CLRT.MovingRoot

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {D : T → ℂ → ℂ}

private theorem slope_control
    (ha : ∀ t, deriv (D t) 0 ≠ 0)
    (hc : Continuous (fun p : T × ℂ => deriv (D p.1) p.2)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖deriv (D t) z / deriv (D t) 0 - 1‖ ≤ 1 / 16 := by
  let V := {p : T × ℂ | ‖deriv (D p.1) p.2 / deriv (D p.1) 0 - 1‖ < 1 / 16}
  have hz : Continuous (fun p : T × ℂ => deriv (D p.1) 0) :=
    hc.comp (continuous_fst.prodMk continuous_const)
  have ho : IsOpen V := isOpen_lt
    ((hc.div hz (fun p => ha p.1)).sub continuous_const).norm continuous_const
  have hsub : (univ : Set T) ×ˢ {(0:ℂ)} ⊆ V := by
    rintro ⟨t,z⟩ ⟨_,hz'⟩
    change z = 0 at hz'
    subst z
    simp [V,div_self (ha t)]
  obtain ⟨U,W,_,hw,hu,h0,huw⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton ho hsub
  obtain ⟨R,hR,hmem⟩ := nhds_basis_closedBall.mem_iff.mp
    (hw.mem_nhds (h0 (mem_singleton _)))
  refine ⟨R,hR,fun t z hz' => ?_⟩
  exact le_of_lt (huw (show (t,z) ∈ U ×ˢ W from ⟨hu (mem_univ t),hmem hz'⟩))

/-- `lem:exact`. For every sufficiently small r the family is uniformly
linear to within r/8 after dividing by its derivative at the center. -/
theorem uniform_linear
    (h0 : ∀ t, D t 0 = 0)
    (ha : ∀ t, deriv (D t) 0 ≠ 0)
    (hc : Continuous (fun p : T × ℂ => deriv (D p.1) p.2))
    (hd : ∀ t, Differentiable ℂ (D t)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioc (0:ℝ) R, ∀ t, ∀ z ∈ closedBall (0 : ℂ) (2*r),
      ‖D t z / deriv (D t) 0 - z‖ ≤ r/8 := by
  obtain ⟨R,hR,hb⟩ := slope_control ha hc
  refine ⟨R/2, by positivity, ?_⟩
  rintro r ⟨hr,hr'⟩ t z hz
  let g : ℂ → ℂ := fun w => D t w / deriv (D t) 0 - w
  have hg (w : ℂ) : HasDerivAt g (deriv (D t) w / deriv (D t) 0 - 1) w :=
    ((hd t w).hasDerivAt.div_const _).sub (hasDerivAt_id' w)
  have h := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hg w).hasDerivWithinAt) (hb t) (mem_closedBall_self hR.le)
    (closedBall_subset_closedBall (by linarith : 2*r ≤ R) hz)
  simp only [g, h0 t, zero_div, sub_zero] at h
  linarith [mem_closedBall_zero_iff.mp hz]

/-- `lem:exact`. The radius can be taken arbitrarily small. The same
tolerance δ then works for every parameter t and every perturbation H,
as required by `exists_branch_of_approx`. -/
theorem uniform_approx
    (h0 : ∀ t, D t 0 = 0)
    (ha : ∀ t, deriv (D t) 0 ≠ 0)
    (hc : Continuous (fun p : T × ℂ => deriv (D p.1) p.2))
    (hd : ∀ t, Differentiable ℂ (D t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < r ∧ r < ε ∧ 0 < δ ∧ ∀ (t : T) (H : ℂ → ℂ),
      (∀ z ∈ closedBall (0 : ℂ) (2*r), ‖H z - D t z‖ ≤ δ) →
      ∀ z ∈ closedBall (0 : ℂ) (2*r), ‖H z / deriv (D t) 0 - z‖ ≤ r/4 := by
  obtain ⟨R,hR,hb⟩ := uniform_linear h0 ha hc hd
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hε)
  have hz : Continuous (fun t => deriv (D t) 0) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hz.inv₀ ha).continuousOn
  have hm : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  let δ := (r/8) / max C 1
  have hδ : 0 < δ := div_pos (by positivity) hm
  refine ⟨r,δ,hr,hr'.trans_le (min_le_right _ _),hδ,?_⟩
  intro t H he z hmem
  have h := hb r ⟨hr,hr'.le.trans (min_le_left _ _)⟩ t z hmem
  have h' : ‖H z / deriv (D t) 0 - D t z / deriv (D t) 0‖ ≤ r/8 := by
    rw [← sub_div, div_eq_mul_inv, norm_mul]
    have hbound : ‖(deriv (D t) 0)⁻¹‖ ≤ max C 1 :=
      (hC t (mem_univ t)).trans (le_max_left _ _)
    exact (mul_le_mul (he z hmem) hbound (norm_nonneg _) hδ.le).trans_eq
      (div_mul_cancel₀ _ hm.ne')
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (show ‖H z / deriv (D t) 0 - D t z / deriv (D t) 0‖ +
      ‖D t z / deriv (D t) 0 - z‖ ≤ r / 4 by linarith)

end CLRT.MovingRoot
