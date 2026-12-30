module

public import CLRT.Singularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive kernels for the secant at the critical level

This is an alternative route to the endpoint in `sec:rapid`.
If F is a retained kernel, the secant through one is the average
of its derivatives along the segment to one. We first put all such
derivative kernels under common control on a fixed disk.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology CLRT.Singularity
namespace CLRT.Critical

variable {r b M P u d x : ℝ} {F h : ℂ → ℂ}

/-- A fraction of the segment from the center to the query. -/
def towards (x u : ℝ) (z : ℂ) := (x:ℂ) + (u:ℂ) * (z - x)

theorem towards_maps (hu : u ∈ Icc (0:ℝ) 1) :
    MapsTo (towards x u) (closedBall (x:ℂ) r) (closedBall (x:ℂ) r) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm,towards,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (by
    rwa [mem_closedBall,dist_eq_norm] at hz)

/-- Pulling back by a positive fraction of the segment simply scales P. -/
theorem compose (hc : Control F h P x r b M) (hu : u ∈ Ioc (0:ℝ) 1) :
    Control (F ∘ towards x u) (h ∘ towards x u) (P*u) x r b M := by
  have ha (z : ℂ) : HasDerivAt (towards x u) (u:ℂ) z := by
    unfold towards
    simpa only [mul_one] using (((hasDerivAt_id' z).sub_const (x:ℂ)).const_mul (u:ℂ)).const_add (x:ℂ)
  have hb (z : ℂ) : AnalyticAt ℂ (towards x u) z :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  have hm := towards_maps (x := x) (r := r) (Ioc_subset_Icc_self hu)
  have he (t : ℝ) : towards x u t = ((x + u*(t-x) : ℝ):ℂ) := by simp [towards]
  refine ⟨mul_pos hc.pos hu.1,fun z hz => (hc.analytic _ (hm hz)).comp (hb z),
    fun z hz => (hc.logAnalytic _ (hm hz)).comp (hb z),?_,fun _ hz => hc.bound _ (hm hz),?_,?_⟩
  · intro z hz
    rw [((hc.analytic _ (hm hz)).differentiableAt.hasDerivAt.comp z (ha z)).deriv,
      hc.deriv_eq _ (hm hz),Complex.ofReal_mul,Function.comp_apply,Function.comp_apply]
    ring
  · intro t ht
    have hi := hm ht
    rw [Function.comp_apply,he]
    rw [he] at hi
    exact hc.real_pos _ hi
  · intro t ht
    have hi := hm ht
    rw [Function.comp_apply,he]
    rw [he] at hi
    exact hc.slope _ hi

private theorem control_real (hc : Control F h P x r b M)
    {t : ℝ} (ht : (t:ℂ) ∈ ball (x:ℂ) r) : (h t).im = 0 := by
  have hi := ball_subset_closedBall ht
  have hre : ∀ᶠ a : ℝ in 𝓝 t, (F a).im = 0 := by
    filter_upwards [(Complex.continuous_ofReal.tendsto t).eventually
      (isOpen_ball.eventually_mem ht)] with a ha
    exact (hc.real_pos _ (ball_subset_closedBall ha)).1
  obtain ⟨h₁,h₂⟩ := hc.real_pos t hi
  have he := coeff_real (hc.analytic _ hi) hre 1
  simp only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
    hc.deriv_eq _ hi,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,h₁,
    zero_mul,mul_zero,zero_add,add_zero] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc.pos.ne')).resolve_right h₂.ne'

private theorem mul_control (hc : Control F h P x r b M) {a : ℝ} (ha : 0 < a) :
    Control (fun z => (a:ℂ)*F z) h P x r b M := by
  refine ⟨hc.pos,fun z hz => analyticAt_const.mul (hc.analytic z hz),hc.logAnalytic,?_,
    hc.bound,?_,hc.slope⟩
  · intro z hz
    rw [((hc.analytic z hz).differentiableAt.hasDerivAt.const_mul (a:ℂ)).deriv,
      hc.deriv_eq z hz]
    ring
  · intro t ht
    obtain ⟨hi,hp⟩ := hc.real_pos t ht
    simpa only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      hi,mul_zero,zero_mul,sub_zero,add_zero,true_and] using mul_pos ha hp

private theorem copy_control {G : ℂ → ℂ} (hc : Control F h P x r b M)
    (he : ∀ z ∈ closedBall (x:ℂ) r, F =ᶠ[𝓝 z] G) :
    Control G h P x r b M := by
  refine ⟨hc.pos,fun z hz => (hc.analytic z hz).congr (he z hz),hc.logAnalytic,?_,
    hc.bound,?_,hc.slope⟩
  · intro z hz
    rw [← (he z hz).deriv_eq,← (he z hz).eq_of_nhds,hc.deriv_eq _ hz]
  · intro t ht
    rw [← (he t ht).eq_of_nhds]
    exact hc.real_pos t ht

private def derived (T : Term) (h : ℂ → ℂ) : Term :=
  {T with a := fun z => h z * T.a z}

private theorem derivative_amplitude {T : Term} {δ P₀ R β A : ℝ}
    (ht : T.Regular x r b M δ P₀) (hc : Control T.kernel h T.P x R β A)
    (hβ : 0 < β) (hb : 0 < b) (hd : 0 < d) (hd' : d < R) (hr : d ≤ r) :
    (derived T h).Regular x d (β*b) (max M (A*M)) δ P₀ := by
  have hi : closedBall (x:ℂ) d ⊆ closedBall (x:ℂ) r := closedBall_subset_closedBall hr
  have hj : closedBall (x:ℂ) d ⊆ closedBall (x:ℂ) R := closedBall_subset_closedBall hd'.le
  have hx := mem_closedBall_self (x := (x:ℂ)) hd.le
  have he {t : ℝ} (hm : (t:ℂ) ∈ closedBall (x:ℂ) d) :=
    control_real hc (closedBall_subset_ball hd' hm)
  refine ⟨ht.large,ht.angle,ht.log_bound,ht.phase,ht.analytic_s.mono hi,ht.analytic_ω.mono hi,
    fun z hz => (hc.logAnalytic z (hj hz)).mul (ht.analytic_a z (hi hz)),
    fun z hz => (ht.bound_s z (hi hz)).trans (le_max_left _ _),
    fun z hz => (ht.bound_ω z (hi hz)).trans (le_max_left _ _),?_,?_,?_⟩
  · intro z hz
    change ‖h z * T.a z‖ ≤ _
    rw [norm_mul]
    have hh := hc.bound z (hj hz)
    exact (mul_le_mul hh (ht.bound_a z (hi hz)) (norm_nonneg _)
      ((norm_nonneg _).trans hh)).trans (le_max_right _ _)
  · change _ ≤ (h x * T.a x).re
    rw [Complex.mul_re,he hx,zero_mul,sub_zero]
    have hl := hc.slope x (hj hx)
    exact mul_le_mul hl ht.lower hb.le (hβ.le.trans hl)
  · intro t ht'
    obtain ⟨h₁,h₂,h₃⟩ := ht.real t (hi ht')
    refine ⟨h₁,h₂,?_⟩
    change (h t * T.a t).im = 0
    simp [Complex.mul_im,he ht',h₃]

private theorem relax {T : Term} {δ δ' P₀ P₁ : ℝ}
    (ht : T.Regular x r b M δ P₀) (hp : 0 < P₀) (hδ : δ ≤ δ') (hl : P₁ ≤ P₀) :
    T.Regular x r b M δ' P₁ :=
  {ht with large := hl.trans ht.large
           log_bound := ht.log_bound.trans (mul_le_mul_of_nonneg_right hδ
             (hp.le.trans ht.large))}

/-- Uniform positive control of every segment derivative used in the
secant continuation at the endpoint of `sec:rapid`. -/
theorem derivative_control (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ P₀ d β A : ℝ, 0 < δ ∧ 0 < P₀ ∧ 0 < d ∧ 0 < β ∧ 0 < A ∧
      ∀ x ∈ Icc (1:ℝ) 2, ∀ T : Term, T.Regular x r b M δ P₀ →
        ∀ u ∈ Ioc (0:ℝ) 1, ∃ h, Control (deriv T.kernel ∘ towards x u) h (T.P*u) x d β A := by
  obtain ⟨δ₁,P₁,R₁,b₁,M₁,hδ₁,hP₁,hR₁,hb₁,_,h₁⟩ := kernel_control hr hb hM
  let d₀ := min R₁ r / 2
  have hd : 0 < d₀ := half_pos (lt_min hR₁ hr.1)
  have hR : d₀ < R₁ := (half_lt_self (lt_min hR₁ hr.1)).trans_le (min_le_left _ _)
  have hd' : d₀ ≤ r := (half_lt_self (lt_min hR₁ hr.1)).le.trans (min_le_right _ _)
  obtain ⟨δ₂,P₂,R₂,b₂,M₂,hδ₂,hP₂,hR₂,hb₂,hM₂,h₂⟩ :=
    kernel_control (show d₀ ∈ Ioo (0:ℝ) (1/2) from ⟨hd,hd'.trans_lt hr.2⟩)
      (mul_pos hb₁ hb) (hM.trans_le (le_max_left M (M₁*M)))
  have hp := hP₁.trans_le (le_max_left P₁ P₂)
  refine ⟨min δ₁ δ₂,max P₁ P₂,min R₂ d₀,b₂,M₂,lt_min hδ₁ hδ₂,hp,lt_min hR₂ hd,
    hb₂,hM₂,?_⟩
  intro x hx T ht u hu
  obtain ⟨g,hg⟩ := h₁ x hx T (relax ht hp (min_le_left _ _) (le_max_left _ _))
  obtain ⟨k,hk⟩ := h₂ x hx (derived T g) (derivative_amplitude
    (relax ht hp (min_le_right _ _) (le_max_right _ _)) hg hb₁ hb hd hR hd')
  have hk' := hk.shift (y := x) (d := min R₂ d₀) (by simp)
  refine ⟨k ∘ towards x u,compose (copy_control (mul_control hk' hg.pos)
    (G := deriv T.kernel) ?_) hu⟩
  intro z hz
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball
    ((min_le_right R₂ d₀).trans_lt hR) hz)] with w hw
  rw [hg.deriv_eq _ (ball_subset_closedBall hw)]
  simp only [Term.kernel,derived]
  ring

end CLRT.Critical
