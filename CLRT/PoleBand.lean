module
public import CLRT.PoleLimitError
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The O(ε) + o(1) approximation in Appendix E. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace CLRT.Scale

variable {k : ℕ} {τ U K : ℝ}

private theorem target_lip {L R : ℝ} (hL : 0<L) (U K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc L R, ∀ s ∈ Icc L R, ∀ (x : Alt) (r : ℂ),
      x.b ≤ U → ‖r‖ ≤ K →
      ‖poleTarget (1/t) r x - poleTarget (1/s) r x‖ ≤ C*|t-s| := by
  let F (p : ℝ × ℝ × ℂ) :=
    2*(↑(1/p.1) : ℂ)*↑(Real.exp (-(1/p.1)*p.2.1^2/2))*Complex.cos (p.2.2*p.2.1)
  let E := Icc L R ×ˢ (Icc (0:ℝ) U ×ˢ closedBall (0:ℂ) K)
  have ho : ∀ p ∈ E, p.1 ≠ 0 := fun p hp => (hL.trans_le hp.1.1).ne'
  have hr : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hd : ContDiffOn ℝ 1 F E := by
    unfold F
    apply ContDiffOn.mul
    · fun_prop (disch := assumption)
    · exact (Complex.contDiff_cos.restrict_scalars ℝ).comp_contDiffOn (by fun_prop :
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℂ => p.2.2*p.2.1) E)
  obtain ⟨C,hC⟩ := hd.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
  refine ⟨C+1, by positivity,?_⟩
  intro t ht s hs x r hb hr'
  have hp : (x.b,r) ∈ Icc (0:ℝ) U ×ˢ closedBall (0:ℂ) K :=
    ⟨⟨x.hb,hb⟩, mem_closedBall_zero_iff.mpr hr'⟩
  have hh := hC.dist_le_mul (t,x.b,r) ⟨ht,hp⟩ (s,x.b,r) ⟨hs,hp⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,dist_eq_norm_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

/-- On a fixed compact band of positive ratios, the approximation with
the local parameter A/R has an error tending uniformly to zero. -/
theorem J_pole_local (i : Fin k) {L R : ℝ} (hL : 0<L) (U K : ℝ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ A : ℝ in atTop, ∀ (x : Alt) (r : ℂ), x.b ≤ U → ‖r‖ ≤ K →
      radius x/A ∈ Icc L R →
      ‖J i A 1 (r^2) r x - poleTarget (1/(radius x/A)) r x‖ < η := by
  obtain ⟨C,hC,hlip⟩ := target_lip (R:=R) hL U K
  by_contra! h
  have bad (m : ℕ) : ∃ A ≥ (m:ℝ), ∃ (x : Alt) (r : ℂ), x.b ≤ U ∧ ‖r‖ ≤ K ∧
      radius x/A ∈ Icc L R ∧
      η ≤ ‖J i A 1 (r^2) r x - poleTarget (1/(radius x/A)) r x‖ := by
    obtain ⟨A,ha,hb⟩ := (h.and_eventually (eventually_ge_atTop (m:ℝ))).exists
    exact ⟨A,hb,ha⟩
  choose A hA x r hx hr hR hbad using bad
  have ht : Tendsto A atTop atTop := tendsto_atTop_mono hA tendsto_natCast_atTop_atTop
  obtain ⟨s,hs,e,he,he'⟩ := isCompact_Icc.tendsto_subseq hR
  have hs' := hL.trans_le hs.1
  obtain ⟨δ,hδ,hd⟩ := J_pole_uniform i (one_div_pos.mpr hs') U K (half_pos hη)
  obtain ⟨j,hj,hdist⟩ := ((ht.comp he.tendsto_atTop |>.eventually hd).and
    (he'.eventually (ball_mem_nhds _ (lt_min hδ (div_pos (half_pos hη) hC))))).exists
  have hne : |radius (x (e j))/A (e j)-s| < min δ (η/2/C) := by
    simpa [mem_ball,Real.dist_eq] using hdist
  have hj' := hj _ _ (hx (e j)) (hr (e j)) (by rw [one_div_one_div]; exact (lt_min_iff.mp hne).1)
  have hs'' := (hlip _ (hR (e j)) s hs _ _ (hx (e j)) (hr (e j))).trans_lt
    ((lt_div_iff₀' hC).mp (lt_min_iff.mp hne).2)
  rw [norm_sub_rev] at hs''
  exact (hbad (e j)).not_gt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hj' hs'').trans_eq (add_halves η)))

/-- Appendix E, before the c-derivative. The O(ε) constant does not
depend on ε. The residual o(1) is uniform on the whole bounded b and
complex-root domain, simultaneously over the stated radial bands. -/
theorem J_pole_band (i : Fin k) (hτ : 0<τ) (U K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0<η → ∀ᶠ A : ℝ in atTop,
      ∀ ε ≤ 1/(2*τ), ∀ (x : Alt) (r : ℂ), x.b ≤ U → ‖r‖ ≤ K →
        |radius x/A - 1/τ| ≤ ε →
        ‖J i A 1 (r^2) r x - poleTarget τ r x‖ ≤ C*ε + η := by
  have hp : 0 < 1/(2*τ) := by positivity
  have he : 1/τ = 2*(1/(2*τ)) := by ring
  have he' : 2/τ = 2*(1/τ) := by ring
  have ht : 1/τ ∈ Icc (1/(2*τ)) (2/τ) := by constructor <;> linarith
  obtain ⟨C,hC,hLip⟩ := target_lip (R:=2/τ) hp U K
  refine ⟨C,hC,?_⟩
  intro η hη
  filter_upwards [J_pole_local (R:=2/τ) i hp U K hη] with A hA
  intro ε hε x r hb hr h
  have hh : radius x/A ∈ Icc (1/(2*τ)) (2/τ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith
  have hs := hLip _ hh _ ht x r hb hr
  rw [one_div_one_div] at hs
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hA x r hb hr hh).le (hs.trans (mul_le_mul_of_nonneg_left h hC.le)))

end CLRT.Scale

