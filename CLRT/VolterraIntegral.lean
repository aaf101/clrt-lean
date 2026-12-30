module

public import CLRT.VolterraIntegralFixed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A solution of the normalized first Volterra row

The single weighted contraction on the full interval avoids a separate
continuation step from zero. Undoing the weight gives the original
integral equation also at the endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Volterra

variable {d L B κ : ℝ} {ω : ℂ} {H : ℝ → ℝ → ℂ} {g : ℝ → ℂ}

private theorem undo_step (ω : ℂ) (H : ℝ → ℝ → ℂ) (L : ℝ) (g : ℝ → ℂ) (x t : ℝ) :
    normalized ω H x t * recover L g (t*x) =
      ω + (x:ℂ) * Real.exp (L*x) * integrand ω H L g x t := by
  have h₁ : (Real.exp (L*x):ℂ) * Real.exp (-L*x) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  have h₂ : (Real.exp (L*(t*x)):ℂ) = (Real.exp (L*x):ℂ) * Real.exp (-L*x*(1-t)) := by
    rw [← Complex.ofReal_mul,← Real.exp_add,show L*x + -L*x*(1-t) = L*(t*x) by ring]
  rw [recover,integrand,h₂,Complex.ofReal_mul]
  calc
    _ = ω + (x:ℂ) * ((Real.exp (L*x):ℂ) * Real.exp (-L*x)) * H x t +
        (x:ℂ) * Real.exp (L*x) *
          ((t:ℂ) * Real.exp (-L*x*(1-t)) * normalized ω H x t * g (t*x)) := by
      rw [h₁,normalized]
      ring
    _ = _ := by ring

/-- `eq:volterra`. Conversion of the weighted fixed point into the
original scalar equation, without division by the independent variable. -/
theorem recover_equation (hω : 0 < ω.re)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hg : ContinuousOn g (Icc 0 d)) (he : ∀ x ∈ Icc 0 d, step ω H L g x = g x)
    (x : ℝ) (hx : x ∈ Icc 0 d) :
    recover L g x = ∫ t in (0:ℝ)..1,
      (t:ℂ)^(ω-1) * normalized ω H x t * recover L g (t*x) := by
  have hn : ω ≠ 0 := by rintro rfl; simp at hω
  have hi : ContinuousOn (integrand ω H L g x) (Icc (0:ℝ) 1) :=
    (integrand_continuous ω L hH hg).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
  have h (t : ℝ) :
      (t:ℂ)^(ω-1) * normalized ω H x t * recover L g (t*x) =
        (t:ℂ)^(ω-1) * ω + (x:ℂ) * Real.exp (L*x) * ((t:ℂ)^(ω-1) * integrand ω H L g x t) := by
    rw [mul_assoc,undo_step]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((cpow_integrable hω).mul_const ω)
      ((weighted_integrable hω hi).const_mul _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,cpow_mass hω,inv_mul_cancel₀ hn]
  exact congrArg (fun z => 1 + (x:ℂ)*Real.exp (L*x)*z) (he x hx).symm

/-- `lem:flat`. The restored scalar weight has a uniform bound on the
whole integration interval, provided the input bounds are common. -/
theorem recover_bound {N : ℝ} (hL : 0 < L)
    (hn : ∀ x ∈ Icc 0 d, ‖g x‖ ≤ N) (x : ℝ) (hx : x ∈ Icc 0 d) :
    ‖recover L g x‖ ≤ 1 + d * Real.exp (L*d) * N := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,norm_mul,Complex.norm_of_nonneg hx.1,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hd := hx.1.trans hx.2
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul hx.2
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hL.le)) (Real.exp_pos _).le hd)
    (hn x hx) (norm_nonneg _) (by positivity))

/-- `lem:flat`. Select a common exponential weight whenever the
constant part of the contraction has a uniform gap below one. -/
theorem choose_weight {q : ℝ} (hq : q < 1) (B : ℝ) :
    ∃ L : ℝ, 0 < L ∧ q + B*(2/L) < 1 := by
  have ht : Tendsto (fun L : ℝ => q + B*(2/L)) atTop (𝓝 q) := by
    simpa only [id_eq,mul_zero,add_zero] using
      (((tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop 2).const_mul B).const_add q
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hq))).exists

/-- `eq:volterra`, first row. Solve the scalar integral equation on
the entire interval. The prescribed normalization is attained at zero. -/
theorem scalar_solution (hd : 0 ≤ d) (hω : 0 < ω.re) (hk : ‖ω‖ < 1 + ω.re)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1)) :
    ∃ w : ℝ → ℂ, Continuous w ∧ w 0 = 1 ∧
      ∀ x ∈ Icc 0 d, w x = ∫ t in (0:ℝ)..1,
        (t:ℂ)^(ω-1) * normalized ω H x t * w (t*x) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hB : 0 ≤ C := (norm_nonneg _).trans (hC (0,0) ⟨⟨le_rfl,hd⟩,⟨le_rfl,zero_le_one⟩⟩)
  have h₀ := (div_lt_one (by positivity : 0 < 1 + ω.re)).mpr hk
  obtain ⟨L,hL,hl⟩ := choose_weight h₀ C
  obtain ⟨g,hg,he,_⟩ := fixed_point hd hω hL hH hB
    (fun x hx t ht => hC (x,t) ⟨hx,ht⟩) le_rfl hl
  refine ⟨recover L g,?_,by simp [recover],recover_equation hω hH hg.continuousOn he⟩
  unfold recover
  fun_prop

end CLRT.Volterra
