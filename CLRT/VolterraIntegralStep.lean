module

public import CLRT.VolterraIntegralWeight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The renormalized scalar Volterra operator

For the first row of `eq:volterra`, write the normalized continuous
kernel as ω + x H(x,t). Use w(x) = 1 + x exp(Lx) g(x). The resulting
map in g is continuous at zero and contracts on the full interval
when L is sufficiently large.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Volterra

variable {d L x : ℝ} {ω : ℂ} {H : ℝ → ℝ → ℂ} {g : ℝ → ℂ}

/-- `eq:volterra`. The kernel of the first row after division by
the diagonal and removal of the factor x. -/
def normalized (ω : ℂ) (H : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ := ω + x * H x t

/-- `eq:volterra`. The transformed integrand apart from the power
weight, with an explicit value at x = 0. -/
def integrand (ω : ℂ) (H : ℝ → ℝ → ℂ) (L : ℝ) (g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  Real.exp (-L*x) * H x t +
    (t:ℂ) * Real.exp (-L*x*(1-t)) * normalized ω H x t * g (t*x)

/-- The scalar fixed point map for `eq:volterra`. -/
def step (ω : ℂ) (H : ℝ → ℝ → ℂ) (L : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * integrand ω H L g x t

/-- Undo the weighted normalization in `eq:volterra`. -/
def recover (L : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := 1 + (x:ℂ) * Real.exp (L*x) * g x

theorem mul_mem (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) d) :
    t*x ∈ Icc (0:ℝ) d :=
  ⟨mul_nonneg ht.1 hx.1,(mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

private theorem section_continuous {F : ℝ → ℝ → ℂ}
    (h : ContinuousOn (Function.uncurry F) (Icc 0 d ×ˢ Icc 0 1))
    (hx : x ∈ Icc 0 d) : ContinuousOn (F x) (Icc 0 1) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)

theorem integrand_continuous (ω : ℂ) (L : ℝ)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hg : ContinuousOn g (Icc 0 d)) :
    ContinuousOn (Function.uncurry (integrand ω H L g)) (Icc 0 d ×ˢ Icc 0 1) := by
  have hH' : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 d ×ˢ Icc 0 1) := hH
  have hg' : ContinuousOn (fun p : ℝ × ℝ => g (p.2*p.1)) (Icc 0 d ×ˢ Icc 0 1) :=
    hg.comp (continuous_snd.mul continuous_fst).continuousOn (fun _ hp => mul_mem hp.2 hp.1)
  have e₁ : Continuous (fun p : ℝ × ℝ => (Real.exp (-L*p.1):ℂ)) := by fun_prop
  have e₂ : Continuous (fun p : ℝ × ℝ => (p.2:ℂ) * (Real.exp (-L*p.1*(1-p.2)):ℂ)) := by
    fun_prop
  have hk := (continuousOn_const (c := ω)).add
    ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hH')
  exact (e₁.continuousOn.mul hH').add ((e₂.continuousOn.mul hk).mul hg')

/-- `eq:volterra`. A continuous kernel remains continuous in its first
argument after integration against the possibly singular power weight. -/
theorem continuous_weighted (hω : 0 < ω.re)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * H x t) (Icc 0 d) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (cpow_integrable hω)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply continuousOn_of_dominated (bound := fun t : ℝ => ‖(t:ℂ)^(ω-1)‖ * B)
  · intro x hx
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (weighted_integrable hω (section_continuous hH hx))).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · exact hi.norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact continuousOn_const.mul (hH.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx => ⟨hx,Ioc_subset_Icc_self ht⟩))

theorem step_continuous (L : ℝ) (hω : 0 < ω.re)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hg : ContinuousOn g (Icc 0 d)) :
    ContinuousOn (step ω H L g) (Icc 0 d) :=
  continuous_weighted hω (integrand_continuous ω L hH hg)

private theorem term_diff {t B N : ℝ} {g' : ℝ → ℂ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hx : 0 ≤ x) (hH : ‖H x t‖ ≤ B)
    (h : ‖g (t*x) - g' (t*x)‖ ≤ N) :
    ‖integrand ω H L g x t - integrand ω H L g' x t‖ ≤
      t * Real.exp (-L*x*(1-t)) * (‖ω‖ + x*B) * N := by
  have hk : ‖normalized ω H x t‖ ≤ ‖ω‖ + x*B := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul,Complex.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hH hx
  rw [integrand,integrand,add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_mul,norm_mul,
    Complex.norm_of_nonneg ht.1.le,Complex.norm_of_nonneg (Real.exp_pos _).le]
  have ht' := ht.1.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) h (norm_nonneg _)
    (mul_nonneg (by positivity) (le_trans (norm_nonneg _) hk))

/-- `eq:volterra`. The scalar iteration is Lipschitz on the full
interval, with a coefficient independent of its upper endpoint. -/
theorem step_diff {g' : ℝ → ℂ} {B N : ℝ} (hω : 0 < ω.re) (hL : 0 < L)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hB : 0 ≤ B) (hb : ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, ‖H x t‖ ≤ B)
    (hg : ContinuousOn g (Icc 0 d)) (hg' : ContinuousOn g' (Icc 0 d))
    (hN : 0 ≤ N) (hn : ∀ x ∈ Icc 0 d, ‖g x - g' x‖ ≤ N) (hx : x ∈ Icc 0 d) :
    ‖step ω H L g x - step ω H L g' x‖ ≤ (‖ω‖/(1+ω.re) + B*(2/L)) * N := by
  have h₁ := weighted_integrable hω (section_continuous (integrand_continuous ω L hH hg) hx)
  have h₂ := weighted_integrable hω (section_continuous (integrand_continuous ω L hH hg') hx)
  rw [step,step,← intervalIntegral.integral_sub h₁ h₂]
  simp_rw [← mul_sub]
  apply weighted_schwarz hω (norm_nonneg _) hB hN hx.1 hL
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  exact term_diff ht hx.1 (hb _ hx _ ht') (hn _ (mul_mem ht' hx))

end CLRT.Volterra
