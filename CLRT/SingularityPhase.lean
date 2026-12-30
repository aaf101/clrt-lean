module

public import CLRT.SingularityControl
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the phase and amplitude

On a strictly smaller disk, the amplitude stays away from zero and
the derivative of the phase has positive real part. Dividing the
logarithmic derivative by the large parameter then yields the common
bounds in `lem:singularity`.
-/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Singularity

variable {r b M P D : ℝ} {f a p : ℂ → ℂ} {x z : ℂ}

private theorem derivative_estimate (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ closedBall x r, ‖f z‖ ≤ M)
    (hz : z ∈ closedBall x (r/2)) :
    ‖deriv f z‖ ≤ M / (r/2) := by
  have hsub : closedBall z (r/2) ⊆ closedBall x r :=
    closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hz])
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
  · exact (hf.differentiableOn.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  · exact fun w hw => hb w (hsub (sphere_subset_closedBall hw))

private theorem uniform_interior (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ ∈ Ioc (0:ℝ) r, ∀ {f : ℂ → ℂ} {x : ℂ}, AnalyticOnNhd ℂ f (closedBall x r) →
      (∀ z ∈ closedBall x r, ‖f z‖ ≤ M) → b ≤ (f x).re →
      ∀ z ∈ closedBall x δ, b/2 ≤ (f z).re := by
  let L := (M+M)/r
  have hL : 0 < L := by unfold L; positivity
  let δ := min (r/2) ((b/2)/L)
  have hδ : δ < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  refine ⟨δ,⟨by unfold δ; positivity,hδ.le⟩,?_⟩
  intro f x hf hbound hx z hz
  have hm : MapsTo f (ball x r) (closedBall (f x) (M+M)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hbound y (ball_subset_closedBall hy)) (hbound x (mem_closedBall_self hr.le)))
  have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hf.differentiableOn.mono ball_subset_closedBall) hm (closedBall_subset_ball hδ hz)
  have he : dist (f z) (f x) ≤ b/2 := by
    apply hd.trans
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp ((mem_closedBall.mp hz).trans (min_le_right _ _))
  rw [dist_comm, dist_eq_norm] at he
  have h := ((Complex.re_le_norm _).trans he)
  rw [Complex.sub_re] at h
  linarith only [h,hx]

private theorem correction_estimate (hb : 0 < b) (hP : 0 < P)
    (hlarge : D / ((b/2)*(b/4)) ≤ P)
    (ha : b/2 ≤ (a z).re) (hd : ‖deriv a z‖ ≤ D) :
    ‖deriv a z / (P * a z)‖ ≤ b/4 := by
  have hn := ha.trans (Complex.re_le_norm _)
  have hn' := (show 0 < b/2 by positivity).trans_le hn
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.le,
    div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hlarge
  exact hd.trans (hlarge.trans (by
    rw [mul_comm (b/4), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) hP.le))

private theorem local_control {x : ℝ} (hb : 0 < b) (hP : 0 < P)
    (hlarge : D / ((b/2)*(b/4)) ≤ P)
    (ha : AnalyticOnNhd ℂ a (closedBall (x:ℂ) r))
    (hp : AnalyticOnNhd ℂ p (closedBall (x:ℂ) r))
    (ha' : ∀ z ∈ closedBall (x:ℂ) r, ‖deriv a z‖ ≤ D)
    (hp' : ∀ z ∈ closedBall (x:ℂ) r, ‖deriv p z‖ ≤ D)
    (hla : ∀ z ∈ closedBall (x:ℂ) r, b/2 ≤ (a z).re)
    (hlp : ∀ z ∈ closedBall (x:ℂ) r, b/2 ≤ (deriv p z).re)
    (hre : ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (a t).im = 0 ∧ (p t).im = 0) :
    ∃ h, Control (fun z => a z * Complex.exp (P * p z)) h P x r (b/4) (D+b/4) := by
  have hP' : (P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hn (z) (hz : z ∈ closedBall (x:ℂ) r) : a z ≠ 0 := by
    have h := (show 0 < b/2 by positivity).trans_le (hla z hz)
    exact fun he => h.ne' (congrArg Complex.re he)
  have hcorr (z) (hz : z ∈ closedBall (x:ℂ) r) :=
    correction_estimate hb hP hlarge (hla z hz) (ha' z hz)
  refine ⟨fun z => deriv p z + deriv a z / (P * a z),hP,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (ha z hz).mul ((analyticAt_const.mul (hp z hz)).cexp)
  · intro z hz
    exact (hp z hz).deriv.add
      ((ha z hz).deriv.div (analyticAt_const.mul (ha z hz)) (mul_ne_zero hP' (hn z hz)))
  · intro z hz
    have hd := (ha z hz).differentiableAt.hasDerivAt.mul
      (((hp z hz).differentiableAt.hasDerivAt.const_mul (P:ℂ)).cexp)
    refine hd.deriv.trans ?_
    have hne := hn z hz
    field_simp
    ring
  · intro z hz
    exact (norm_add_le _ _).trans (add_le_add (hp' z hz) (hcorr z hz))
  · intro t ht
    obtain ⟨hat,hpt⟩ := hre t ht
    have hapos := (show 0 < b/2 by positivity).trans_le (hla _ ht)
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_im, Complex.exp_re, hat, hpt,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero, sub_zero,
      Real.sin_zero, Real.cos_zero, mul_one, true_and]
    exact mul_pos hapos (Real.exp_pos _)
  · intro t ht
    have h := (Complex.abs_re_le_norm _).trans (hcorr t ht)
    rw [Complex.add_re]
    linarith only [(abs_le.mp h).1,hlp t ht]

/-- `lem:singularity`. Analytic and bounded amplitudes and phases with
positive amplitude and phase derivative at the real center yield a
uniform disk and logarithmic derivative bounds for every sufficiently
large parameter. The disk and bounds are independent of the center. -/
theorem phase_control {r b M : ℝ} (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ r' ∈ Ioc (0:ℝ) r, ∃ b' : ℝ, 0 < b' ∧ ∃ M' : ℝ, 0 < M' ∧
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ {P x : ℝ} {a p : ℂ → ℂ}, P₀ ≤ P →
      AnalyticOnNhd ℂ a (closedBall (x:ℂ) r) →
      AnalyticOnNhd ℂ p (closedBall (x:ℂ) r) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖a z‖ ≤ M) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖p z‖ ≤ M) →
      b ≤ (a x).re → b ≤ (deriv p x).re →
      (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (a t).im = 0 ∧ (p t).im = 0) →
      ∃ h, Control (fun z => a z * Complex.exp (P * p z)) h P x r' b' M' := by
  let D := M/(r/2)
  have hD : 0 < D := by unfold D; positivity
  have hr' : 0 < r/2 := by positivity
  obtain ⟨δ,hδ,hu⟩ := uniform_interior hr' hb (show 0 < M+D by positivity)
  have hhalf : r/2 ≤ r := by linarith
  let P₀ := D/((b/2)*(b/4))
  have hP₀ : 0 < P₀ := by unfold P₀; positivity
  refine ⟨δ,⟨hδ.1,hδ.2.trans hhalf⟩,b/4,by positivity,D+b/4,by positivity,
    P₀,hP₀,?_⟩
  intro P x a p hP ha hp hA hB h₁ h₂ hre
  have hsub : closedBall (x:ℂ) δ ⊆ closedBall (x:ℂ) (r/2) :=
    closedBall_subset_closedBall hδ.2
  have hsub' : closedBall (x:ℂ) (r/2) ⊆ closedBall (x:ℂ) r :=
    closedBall_subset_closedBall hhalf
  have hs := hsub.trans hsub'
  refine local_control hb (hP₀.trans_le hP) hP (ha.mono hs) (hp.mono hs)
    (fun z hz => derivative_estimate hr ha hA (hsub hz))
    (fun z hz => derivative_estimate hr hp hB (hsub hz)) ?_ ?_
    (fun t ht => hre t (hs ht))
  · exact hu (ha.mono hsub') (fun z hz => (hA z (hsub' hz)).trans
      (le_add_of_nonneg_right hD.le)) h₁
  · exact hu (hp.deriv.mono hsub') (fun z hz => (derivative_estimate hr hp hB hz).trans
      (le_add_of_nonneg_left hM.le)) h₂

end CLRT.Singularity
