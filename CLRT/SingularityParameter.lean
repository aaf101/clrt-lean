module

public import CLRT.SingularityParameterDefs
public import CLRT.SingularityPhase
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform phase estimates for `lem:singularity`. -/

@[expose] public section
noncomputable section
open Set Metric Filter
namespace CLRT.Singularity

variable {x r M P δ : ℝ} {f s ω : ℂ → ℂ}

private theorem disk_bounds (hr : r ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (1:ℝ) 2)
    {z : ℂ} (hz : z ∈ closedBall (x:ℂ) r) : 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := by
  have hn : ‖(x:ℂ)‖ = x := by
    rw [Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hx.1)]
  rw [mem_closedBall,dist_eq_norm] at hz
  have hu := norm_sub_norm_le z (x:ℂ)
  have hl := norm_sub_norm_le (x:ℂ) z
  rw [norm_sub_rev] at hl
  constructor <;> linarith only [hu,hl,hn,hz,hx.1,hx.2,hr.2]

private theorem base_deriv (hx : x ∈ Icc (1:ℝ) 2) :
    1/4 ≤ (deriv (fun z : ℂ => 1 - 1/z) (x:ℂ)).re := by
  have hp := zero_lt_one.trans_le hx.1
  have he : deriv (fun z : ℂ => 1 - 1/z) (x:ℂ) = ((1 / x^2 : ℝ):ℂ) := by
    simp [one_div]
  rw [he,Complex.ofReal_re]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hx.1,hx.2])

private theorem base_bounds (hr : r ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (1:ℝ) 2)
    (hf : f = id ∨ f = fun z => 1 - 1/z) :
    AnalyticOnNhd ℂ f (closedBall (x:ℂ) r) ∧
    (∀ z ∈ closedBall (x:ℂ) r, ‖f z‖ ≤ 3) ∧
    (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (f t).im = 0) ∧ 1/4 ≤ (deriv f x).re := by
  rcases hf with rfl|rfl
  · refine ⟨fun _ _ => analyticAt_id,fun z hz => (disk_bounds hr hx hz).2,
      fun t _ => rfl,?_⟩
    norm_num
  · refine ⟨?_,?_,?_,base_deriv hx⟩
    · intro z hz
      have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) (disk_bounds hr hx hz).1
      exact analyticAt_const.sub (analyticAt_const.div analyticAt_id (norm_pos_iff.mp hp))
    · intro z hz
      apply (norm_sub_le _ _).trans
      rw [norm_div,norm_one]
      have he := one_div_le_one_div_of_le (by norm_num) (disk_bounds hr hx hz).1
      linarith only [he]
    · intro t _
      simp

private theorem center_deriv (hr : 0 < r)
    (hs : AnalyticOnNhd ℂ s (closedBall (x:ℂ) r))
    (hb : ∀ z ∈ closedBall (x:ℂ) r, ‖s z‖ ≤ M) : ‖deriv s x‖ ≤ M / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hs.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
    (fun _ hz => hb _ (sphere_subset_closedBall hz))

private theorem correction_norm {z : ℂ} {w : ℝ} (hP : 0 < P)
    (hz : ‖z‖ ≤ M) (hw : |Real.log w| ≤ δ*P) :
    ‖z * Real.log w / P‖ ≤ M*δ := by
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg hP.le,div_le_iff₀ hP,mul_assoc]
  exact mul_le_mul hz hw (abs_nonneg _) ((norm_nonneg _).trans hz)

private theorem log_large (hδ : 0 < δ) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ P : ℝ, P₀ ≤ P → |Real.log P| ≤ δ*P := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hδ)
  refine ⟨max 1 a,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro P hP
  have h := max_le_iff.mp hP
  simpa only [id_eq,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le h.1)] using ha P h.2

private theorem parameter_deriv {v : ℝ} (hr : 0 < r) (hP : 0 < P)
    (hlog : |Real.log P| ≤ δ*P) (hv : |Real.log v| ≤ δ*P)
    (hf : AnalyticOnNhd ℂ f (closedBall (x:ℂ) r))
    (hs : AnalyticOnNhd ℂ s (closedBall (x:ℂ) r))
    (hω : AnalyticOnNhd ℂ ω (closedBall (x:ℂ) r))
    (hsb : ∀ z ∈ closedBall (x:ℂ) r, ‖s z‖ ≤ M)
    (hωb : ∀ z ∈ closedBall (x:ℂ) r, ‖ω z‖ ≤ M)
    (hbase : 1/4 ≤ (deriv f x).re) :
    1/4 - 2*(M/r*δ) ≤ (deriv (parameterPhase f s ω P v) x).re := by
  have hi := mem_closedBall_self (x := (x:ℂ)) hr.le
  have hd := ((hf _ hi).differentiableAt.hasDerivAt.add
    (((hs _ hi).differentiableAt.hasDerivAt.mul_const (Real.log v:ℂ)).div_const (P:ℂ))).sub
    (((hω _ hi).differentiableAt.hasDerivAt.mul_const (Real.log P:ℂ)).div_const (P:ℂ))
  have h₁ := (Complex.abs_re_le_norm _).trans (correction_norm hP (center_deriv hr hs hsb) hv)
  have h₂ := (Complex.re_le_norm _).trans (correction_norm hP (center_deriv hr hω hωb) hlog)
  have he : deriv (parameterPhase f s ω P v) x = _ := hd.deriv
  rw [he,Complex.sub_re,Complex.add_re]
  linarith only [hbase,(abs_le.mp h₁).1,h₂]

/-- `lem:singularity`. A single angular cutoff and large-parameter threshold give
uniform bounds and a strictly positive phase derivative. The constants are
independent of the center, the choice of base function and the two coefficient
functions subject to their common disk bound. -/
theorem parameter_bounds {r M : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ P₀ : ℝ, 0 < P₀ ∧ ∃ m : ℝ, 0 < m ∧ ∃ B : ℝ, 0 < B ∧
    ∀ {P v x : ℝ} {f s ω : ℂ → ℂ}, P₀ ≤ P → v ∈ Ioc (0:ℝ) 1 →
      |Real.log v| ≤ δ*P → x ∈ Icc (1:ℝ) 2 → (f = id ∨ f = fun z => 1 - 1/z) →
      AnalyticOnNhd ℂ s (closedBall (x:ℂ) r) →
      AnalyticOnNhd ℂ ω (closedBall (x:ℂ) r) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖s z‖ ≤ M) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖ω z‖ ≤ M) →
      (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (s t).im = 0 ∧ (ω t).im = 0) →
      let p := parameterPhase f s ω P v
      AnalyticOnNhd ℂ p (closedBall (x:ℂ) r) ∧
      (∀ z ∈ closedBall (x:ℂ) r, ‖p z‖ ≤ B) ∧
      (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (p t).im = 0) ∧
      m ≤ (deriv p x).re := by
  let δ := r / (16*M)
  have hr₀ := hr.1
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P₀,h₀,hbig⟩ := log_large hδ
  refine ⟨δ,hδ,P₀,h₀,1/8,by norm_num,3 + M*δ + M*δ,by positivity,?_⟩
  intro P v x f s ω hP _ hlog hx hf hs hω hsb hωb hre
  have hp := h₀.trans_le hP
  obtain ⟨ha,hb,hi,hd⟩ := base_bounds hr hx hf
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have hne := Complex.ofReal_ne_zero.mpr hp.ne'
    exact ((ha z hz).add (((hs z hz).mul analyticAt_const).div analyticAt_const hne)).sub
      (((hω z hz).mul analyticAt_const).div analyticAt_const hne)
  · intro z hz
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hb z hz) (correction_norm hp (hsb z hz) hlog)))
      (correction_norm hp (hωb z hz) (hbig P hP)))
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hre t ht
    simp [parameterPhase,hi t ht,h₁,h₂]
  · refine le_trans ?_ (parameter_deriv hr₀ hp (hbig P hP) hlog ha hs hω hsb hωb hd)
    have he : M/r*δ = 1/16 := by unfold δ; field_simp
    rw [he]
    norm_num

/-- `lem:singularity`. Combine the uniform phase estimate with amplitude
positivity at the center. Both families of kernels obey the same logarithmic
derivative bounds on one smaller disk. -/
theorem parameter_control {r b M : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b)
    (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r' ∈ Ioc (0:ℝ) r, ∃ b' : ℝ, 0 < b' ∧ ∃ M' : ℝ, 0 < M' ∧
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ {P v x : ℝ} {f s ω a : ℂ → ℂ}, P₀ ≤ P →
      v ∈ Ioc (0:ℝ) 1 → |Real.log v| ≤ δ*P → x ∈ Icc (1:ℝ) 2 →
      (f = id ∨ f = fun z => 1 - 1/z) →
      AnalyticOnNhd ℂ s (closedBall (x:ℂ) r) →
      AnalyticOnNhd ℂ ω (closedBall (x:ℂ) r) →
      AnalyticOnNhd ℂ a (closedBall (x:ℂ) r) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖s z‖ ≤ M) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖ω z‖ ≤ M) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖a z‖ ≤ M) → b ≤ (a x).re →
      (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r →
        (s t).im = 0 ∧ (ω t).im = 0 ∧ (a t).im = 0) →
      ∃ h, Control (fun z => a z * Complex.exp (P * parameterPhase f s ω P v z)) h P x r' b' M' := by
  obtain ⟨δ,hδ,P₁,h₁,m,hm,B,hB,hp⟩ := parameter_bounds hr hM
  obtain ⟨r',hr',b',hb',M',hM',P₂,_,hc⟩ :=
    phase_control hr.1 (lt_min hb hm) (hM.trans_le (le_max_left M B))
  refine ⟨δ,hδ,r',hr',b',hb',M',hM',max P₁ P₂,h₁.trans_le (le_max_left _ _),?_⟩
  intro P v x f s ω a hP hv hlog hx hf hs hω ha hsb hωb hab h₀ hre
  obtain ⟨ht,hu⟩ := max_le_iff.mp hP
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := hp ht hv hlog hx hf hs hω hsb hωb
    (fun t h => ⟨(hre t h).1,(hre t h).2.1⟩)
  exact hc hu ha hp₁ (fun z hz => (hab z hz).trans (le_max_left _ _))
    (fun z hz => (hp₂ z hz).trans (le_max_right _ _))
    ((min_le_left _ _).trans h₀) ((min_le_right _ _).trans hp₄)
    (fun t h => ⟨(hre t h).2.2,hp₃ t h⟩)

end CLRT.Singularity
