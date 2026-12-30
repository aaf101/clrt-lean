module

public import CLRT.SingularityControl
public import CLRT.SingularityPositive
public import CLRT.SingularitySeries

/-!
# Uniform control at centers near the putative singularity

For `lem:singularity`, shift the centers without moving the domain of
integration. A single threshold for positivity then works for every
kernel, center and order.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {F h : ℂ → ℂ} {P x r b M y d : ℝ}

theorem Control.shift (hc : Control F h P x r b M) (hy : |y-x| + d ≤ r) :
    Control F h P y d b M := by
  have hi : closedBall (y:ℂ) d ⊆ closedBall (x:ℂ) r :=
    closedBall_subset_closedBall' (by
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      linarith)
  exact ⟨hc.pos,hc.analytic.mono hi,hc.logAnalytic.mono hi,
    fun z hz => hc.deriv_eq z (hi hz),fun z hz => hc.bound z (hi hz),
    fun t ht => hc.real_pos t (hi ht),fun t ht => hc.slope t (hi ht)⟩


private theorem positive_range (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F h : ℂ → ℂ} {P x : ℝ}, Control F h P x r b M →
      ∀ j : ℕ, K*j ≤ P → ‖coeff F x j‖ = (coeff F x j).re := by
  obtain ⟨K,hK,hp⟩ := coeff_positive hr hb hM
  refine ⟨K,hK,?_⟩
  intro F h P x hc j hj
  have hx := mem_closedBall_self (x := (x:ℂ)) hr.le
  have ha := hc.analytic _ hx
  have he : ∀ᶠ z in 𝓝 (x:ℂ), deriv F z = P * (h z * F z) :=
    Eventually.mono (closedBall_mem_nhds _ hr) hc.deriv_eq
  have hre : ∀ᶠ y : ℝ in 𝓝 x, (F y).im = 0 := by
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually
      (closedBall_mem_nhds _ hr)] with y hy
    exact (hc.real_pos y hy).1
  have hu := hp hc.pos ha hre (hc.real_pos x hx).2 hc.logAnalytic (hc.slope x hx)
    hc.bound he j hj
  have hreal : coeff F x j = ((coeff F x j).re : ℂ) := Complex.ext rfl (coeff_real ha hre j)
  exact (congrArg norm hreal).trans (Complex.norm_of_nonneg hu.le)


/-- `lem:singularity`. The cost of replacing a coefficient by its
absolute value is bounded by the kernel at the center times a geometric
sequence. The base is uniform over the entire controlled family. -/
theorem negative_cost (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {F h : ℂ → ℂ} {P x : ℝ}, Control F h P x r b M →
      (∀ z ∈ closedBall (x:ℂ) r, ‖F z‖ ≤ ‖F x‖ * Real.exp (P*M*r)) →
      ∀ j : ℕ, ‖coeff F x j‖ ≤ (coeff F x j).re + 2*L^j*‖F x‖ := by
  obtain ⟨K,hK,hp⟩ := positive_range hr hb hM
  refine ⟨Real.exp (K*M*r) / r,by positivity,?_⟩
  intro F h P x hc hg j
  rcases le_or_gt (K*j) P with hj|hj
  · exact (hp hc _ hj).le.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : Real.exp (P*M*r) ≤ Real.exp (K*M*r)^j := by
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hj.le (mul_pos hM hr).le]
  have h₂ := (coeff_bound hr hc.analytic hg j).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) (pow_pos hr j).le)
  have h₃ := (abs_le.mp (Complex.abs_re_le_norm (coeff F x j))).1
  rw [div_pow]
  rw [mul_div_assoc] at h₂
  linarith only [h₂,h₃]

end CLRT.Singularity
