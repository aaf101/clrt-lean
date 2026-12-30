module

public import CLRT.VolterraKernelJointTaylor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint dependence of the moving-critical-value kernel in `lem:flat`. -/

@[expose] public section
noncomputable section
open Filter Metric Topology Set
namespace CLRT.Volterra

variable {F : ℂ → ℂ} {R C : ℝ}

private abbrev Params := ℂ × ℂ × ℂ × ℂ

private def domain (R S : ℝ) : Set Params :=
  {p | ‖p.1‖ < S ∧ ‖p.2.1‖ < S ∧ ‖p.2.2.1‖ < S ∧ p.2.2.2 ∈ ball (0:ℂ) R}

private theorem domain_open (R S : ℝ) : IsOpen (domain R S) := by
  unfold domain
  simp only [ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_ball.preimage (show Continuous (fun p : Params => p.2.2.2) by fun_prop))))

private theorem domain_exists {p : Params} (hp : p.2.2.2 ∈ ball (0:ℂ) R) :
    ∃ S, p ∈ domain R S := by
  let S := max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2.1‖)
  have h : max ‖p.2.1‖ ‖p.2.2.1‖ < S+1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one S)
  exact ⟨S+1,lt_of_le_of_lt (le_max_left _ _) (lt_add_one S),
    lt_of_le_of_lt (le_max_left _ _) h,lt_of_le_of_lt (le_max_right _ _) h,hp⟩

private def summand (F : ℂ → ℂ) (m j : ℕ) (p : Params) :=
  taylorM p.1 p.2.1 p.2.2.1 m (j+1) * conv F (j+1) p.2.2.2

private theorem summand_bound (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (m : ℕ) (S : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j, ∀ p ∈ domain R S, ‖summand F m j p‖ ≤ u j := by
  obtain ⟨K,hK,hb⟩ := taylorM_bounded m S
  refine ⟨_,(Real.summable_pow_div_factorial (C*R)).mul_left (K*C),?_⟩
  intro j p hp
  obtain ⟨hs,hl,hc,hr⟩ := hp
  unfold summand
  rw [norm_mul]
  have ht := hb _ _ _ hs.le hl.le hc.le (j+1)
  have hu := conv_bound hC hF j _ hr
  have hz : ‖p.2.2.2‖ ≤ R := by simpa using (mem_ball.mp hr).le
  refine (mul_le_mul ht hu (norm_nonneg _) hK.le).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz j) (by positivity))
    (by positivity)) hK.le)
  rw [pow_succ,mul_pow]
  exact le_of_eq (by ring)

private theorem summand_joint (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (m j : ℕ) (p : Params) (hp : p.2.2.2 ∈ ball (0:ℂ) R) :
    AnalyticAt ℂ (summand F m j) p := by
  have h₁ : AnalyticAt ℂ (fun y : Params => (y.1,y.2.1,y.2.2.1)) p :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
  have h₂ : AnalyticAt ℂ (fun y : Params => y.2.2.2) p :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  exact ((taylorM_joint m (j+1) _).comp h₁).mul
    ((conv_analytic hC hf hF j _ hp).comp (f := fun y : Params => y.2.2.2) h₂)

/-- `lem:flat`. Joint continuity for the full parameter tuple, including c. -/
theorem kernel_M_joint_continuous (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (m : ℕ) :
    ContinuousOn (fun p : ℂ × ℂ × ℂ × ℂ => kernel_M F p.1 p.2.1 p.2.2.1 m p.2.2.2)
      {p | p.2.2.2 ∈ ball (0:ℂ) R} := by
  intro p hp
  obtain ⟨S,hs⟩ := domain_exists (p := p) hp
  obtain ⟨u,hu,hb⟩ := summand_bound hC hF m S
  have h (n : ℕ) : ContinuousOn (fun q => ∑ j ∈ Finset.range n, summand F m j q)
      (domain R S) := by
    apply continuousOn_finsetSum
    exact fun j _ q hq => (summand_joint hC hf hF m j q hq.2.2.2).continuousAt.continuousWithinAt
  have hc := (tendstoUniformlyOn_tsum_nat hu hb).continuousOn
    (Eventually.frequently (Eventually.of_forall h))
  exact (hc.continuousAt ((domain_open R S).mem_nhds hs)).continuousWithinAt

/-- `lem:flat`. The four parameters may all move along arbitrary complex
analytic curves. In particular this covers simultaneous changes induced by λ. -/
theorem kernel_M_curve (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (m : ℕ)
    {s l c r : ℂ → ℂ} {z : ℂ}
    (hs : AnalyticAt ℂ s z) (hl : AnalyticAt ℂ l z)
    (hc : AnalyticAt ℂ c z) (hr : AnalyticAt ℂ r z)
    (hz : r z ∈ ball (0:ℂ) R) :
    AnalyticAt ℂ (fun w => kernel_M F (s w) (l w) (c w) m (r w)) z := by
  let p : ℂ → Params := fun w => (s w,l w,c w,r w)
  have hp : AnalyticAt ℂ p z := hs.prod (hl.prod (hc.prod hr))
  obtain ⟨S,hS⟩ := domain_exists (p := p z) hz
  obtain ⟨u,hu,hb⟩ := summand_bound hC hF m S
  have he : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ p w ∧ p w ∈ domain R S :=
    hp.eventually_analyticAt.and (hp.continuousAt ((domain_open R S).mem_nhds hS))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp he
  have ha (j : ℕ) : DifferentiableOn ℂ (summand F m j ∘ p) (ball z d) := by
    intro w hw
    obtain ⟨ht,hm⟩ := hd' hw
    exact ((summand_joint hC hf hF m j _ hm.2.2.2).comp ht).differentiableAt.differentiableWithinAt
  have hg := Complex.differentiableOn_tsum_of_summable_norm hu ha isOpen_ball
    (fun j w hw => hb j (p w) (hd' hw).2)
  exact hg.analyticOnNhd isOpen_ball z (mem_ball_self hd)

end CLRT.Volterra
