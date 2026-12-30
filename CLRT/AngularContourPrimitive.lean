module

public import CLRT.AngularFinite
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A primitive along finite part rays for the deformation in `lem:angular`. -/

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory Topology
namespace CLRT.Kummer

variable {s a : ℂ} {v : ℝ} {g : ℂ → ℂ}

private theorem ray_neighborhood (ha : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ closedBall a ρ, ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (b*x) := by
  let F := fun p : ℂ × ℝ => p.1 * p.2
  have h : ({a} : Set ℂ) ×ˢ Icc (0:ℝ) v ⊆ F ⁻¹' {z | AnalyticAt ℂ g z} := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    obtain rfl : b = a := hb
    exact ha x hx
  obtain ⟨U,V,ho,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    ((isOpen_analyticAt ℂ g).preimage (show Continuous F by unfold F; fun_prop)) h
  obtain ⟨ρ,hρ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hu (mem_singleton a)))
  exact ⟨ρ,hρ,fun b hb x hx => hs (show (b,x) ∈ U ×ˢ V from ⟨hsub hb,hv hx⟩)⟩

private theorem ray_deriv {x : ℝ} (ha : AnalyticAt ℂ g (a*x)) :
    HasDerivAt (fun y : ℝ => g (a*y)) (a * deriv g (a*x)) x := by
  have h := ha.differentiableAt.hasDerivAt.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).const_mul a)
  rw [mul_one,mul_comm] at h
  exact h.comp_ofReal

private theorem ray_cont (ha : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    ContinuousOn (fun x : ℝ => a * deriv g (a*x)) (Icc 0 v) := by
  intro x hx
  exact (continuousAt_const.mul ((ha x hx).deriv.continuousAt.comp
    (f := fun y : ℝ => a*y) (by fun_prop))).continuousWithinAt

private theorem ray_integrable (hs : -1 < s.re) (hv : 0 < v)
    (ha : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s-1) * (g (a*x) - g (a*↑(0:ℝ)))) volume 0 v := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (ray_cont ha)
  have hd := fun x hx => ray_deriv (ha x hx)
  apply finitePart_integrable (f := fun x => g (a*x)) (L := L) hs hv
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
  intro x hx
  have h := (convex_Icc (0:ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hL (left_mem_Icc.mpr hv.le) hx
  simpa only [sub_zero, Real.norm_of_nonneg hx.1] using h

private theorem ray_factor_deriv {x : ℝ} (hx : 0 < x)
    (ha : AnalyticAt ℂ g (a*x)) :
    HasDerivAt (fun b : ℂ => (x:ℂ)^(s-1) * (g (b*x) - g (b*↑(0:ℝ))))
      ((x:ℂ)^s * deriv g (a*x)) a := by
  have h := ha.differentiableAt.hasDerivAt.comp a ((hasDerivAt_id' a).mul_const (x:ℂ))
  rw [one_mul] at h
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : (x:ℂ)^s * deriv g (a*x) =
      (x:ℂ)^(s-1) * (deriv g (a*x) * x) := by
    rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
    field_simp
  simp only [he,Complex.ofReal_zero,mul_zero]
  exact (h.sub_const (g 0)).const_mul _

private theorem ray_center_deriv (hs : -1 < s.re) (hv : 0 < v)
    (ha : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    HasDerivAt (fun b : ℂ => ∫ x in (0:ℝ)..v, (x:ℂ)^(s-1) * (g (b*x) - g (b*↑(0:ℝ))))
      (∫ x in (0:ℝ)..v, (x:ℂ)^s * deriv g (a*x)) a := by
  obtain ⟨ρ,hρ,hg⟩ := ray_neighborhood ha
  have hc : ContinuousOn (fun p : ℂ × ℝ => deriv g (p.1*p.2))
      (closedBall a ρ ×ˢ Icc (0:ℝ) v) := by
    intro p hp
    exact ((hg _ hp.1 _ hp.2).deriv.continuousAt.comp
      (f := fun p : ℂ × ℝ => p.1*p.2) (by fun_prop)).continuousWithinAt
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hp := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) hs
  have hd := hp.mul_continuousOn (g := fun x : ℝ => deriv g (a*x)) (by
    rw [uIcc_of_le hv.le]
    exact hc.comp (f := fun x : ℝ => (a,x)) (by fun_prop)
      (fun _ hx => ⟨mem_closedBall_self hρ.le,hx⟩))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b x => (x:ℂ)^(s-1) * (g (b*x) - g (b*↑(0:ℝ))))
    (F' := fun b x => (x:ℂ)^s * deriv g (b*x))
    (bound := fun x : ℝ => ‖(x:ℂ)^s‖ * K) (closedBall_mem_nhds a hρ) ?_
    (ray_integrable hs hv ha) ?_ ?_ (hp.norm.mul_const K) ?_).2
  · rw [uIoc_of_le hv.le]
    filter_upwards [closedBall_mem_nhds a hρ] with b hb
    exact (ray_integrable hs hv (hg _ hb)).aestronglyMeasurable
  · rw [uIoc_of_le hv.le]
    exact hd.aestronglyMeasurable
  · rw [uIoc_of_le hv.le]
    refine ae_of_all _ fun x hx b hb => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK (b,x) ⟨hb,Ioc_subset_Icc_self hx⟩) (norm_nonneg _)
  · rw [uIoc_of_le hv.le]
    exact ae_of_all _ fun x hx b hb =>
      ray_factor_deriv hx.1 (hg _ hb _ (Ioc_subset_Icc_self hx))

private theorem finitePart_ray_deriv (hs : -1 < s.re) (hv : 0 < v)
    (ha : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    HasDerivAt (fun b : ℂ => finitePart s v (fun x => g (b*x)))
      (∫ x in (0:ℝ)..v, (x:ℂ)^s * deriv g (a*x)) a := by
  have h := (ray_center_deriv hs hv ha).add_const ((v:ℂ)^s * g 0 / s)
  simpa only [finitePart,Complex.ofReal_zero,mul_zero] using h

/-- `lem:angular`. Differentiating a finite part along moving radial
segments leaves only the derivative at the upper endpoint. -/
theorem finitePart_primitive (hs : -1 < s.re) (hs₀ : s ≠ 0) (hv : 0 < v)
    (ha : 0 < a.re) (hg : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ g (a*x)) :
    HasDerivAt (fun b : ℂ => b^s * finitePart s v (fun x => g (b*x)))
      (a^(s-1) * (v:ℂ)^s * g (a*v)) a := by
  have hp := (hasDerivAt_id' a).cpow_const (c := s)
    (Complex.mem_slitPlane_iff.mpr (Or.inl ha))
  have hf := hp.fun_mul (finitePart_ray_deriv hs hv hg)
  have hi := finitePart_deriv hs hs₀ hv (fun _ hx => ray_deriv (hg _ hx)) (ray_cont hg)
  have he (x : ℝ) : (x:ℂ)^s * (a * deriv g (a*x)) = a * ((x:ℂ)^s * deriv g (a*x)) := by ring
  simp_rw [he] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hpow : a^s = a^(s-1) * a := by
    have hn := Complex.ne_zero_of_re_pos ha
    rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, div_mul_cancel₀ _ hn]
  convert hf using 1
  rw [hpow]
  linear_combination -(a^(s-1)) * hi

end CLRT.Kummer
