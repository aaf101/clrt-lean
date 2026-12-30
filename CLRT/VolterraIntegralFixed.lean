module

public import CLRT.VolterraIntegralStep
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scalar fixed point and its geometric approximation

The same exponential weight gives a contraction on the entire interval.
The bounds on the fixed point and all successive approximations retain
the constants explicitly for use with parameter families.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace CLRT.Volterra

variable {d L B κ : ℝ} {ω : ℂ} {H : ℝ → ℝ → ℂ}

/-- `eq:volterra`. Bound on the first normalized iterate, uniform in x. -/
theorem first_step (hω : 0 < ω.re) (hL : 0 < L)
    (hb : ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, ‖H x t‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 d) :
    ‖step ω H L 0 x‖ ≤ B / ω.re := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by linarith : -1 < ω.re-1)
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun t ht => ?_) (hi.mul_const B)).trans_eq ?_
  · simp only [integrand,Pi.zero_apply,mul_zero,add_zero,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    have he : Real.exp (-L*x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hx.1)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) he).trans (hb x hx t (Ioc_subset_Icc_self ht)))
      (Real.rpow_nonneg ht.1.le _)
  · rw [intervalIntegral.integral_mul_const,rpow_mass hω,mul_comm,mul_one_div]

/-- `eq:volterra`. The scalar step admits a continuous fixed point
for any common bound κ below one on the Lipschitz coefficient. -/
theorem fixed_point (hd : 0 ≤ d) (hω : 0 < ω.re) (hL : 0 < L)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hB : 0 ≤ B) (hb : ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, ‖H x t‖ ≤ B)
    (hk : ‖ω‖/(1+ω.re) + B*(2/L) ≤ κ) (hk' : κ < 1) :
    ∃ g : ℝ → ℂ, Continuous g ∧
      (∀ x ∈ Icc 0 d, step ω H L g x = g x) ∧
      ∀ x ∈ Icc 0 d, ‖g x‖ ≤ (B/ω.re)/(1-κ) := by
  let extend := fun g : C(Icc 0 d, ℂ) => fun x => g (projIcc 0 d hd x)
  have he (g) : Continuous (extend g) := g.continuous.comp continuous_projIcc
  let T : C(Icc 0 d, ℂ) → C(Icc 0 d, ℂ) := fun g =>
    ⟨_,(step_continuous L hω hH (he g).continuousOn).domRestrict⟩
  have hκ : 0 ≤ κ := le_trans (by positivity) hk
  let K : ℝ≥0 := ⟨κ,hκ⟩
  have hc : ContractingWith K T := by
    refine ⟨NNReal.coe_lt_coe.mp hk',LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    apply (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    intro x
    rw [dist_eq_norm]
    have hn (y : ℝ) (_ : y ∈ Icc 0 d) : ‖extend f y - extend g y‖ ≤ dist f g := by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
    exact (step_diff hω hL hH hB hb (he f).continuousOn (he g).continuousOn
      dist_nonneg hn x.property).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)
  let G := ContractingWith.fixedPoint T hc
  have h0 : ‖T 0‖ ≤ B/ω.re := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact first_step hω hL hb x.property
  have hm : ‖G‖ ≤ (B/ω.re)/(1-κ) := by
    have h := hc.dist_fixedPoint_le 0
    rw [dist_zero_left,dist_zero_left] at h
    exact h.trans (div_le_div_of_nonneg_right h0 (sub_nonneg.mpr hk'.le))
  refine ⟨extend G,he G,?_,fun x _ => (G.norm_coe_le_norm _).trans hm⟩
  intro x hx
  have h : T G = G := hc.fixedPoint_isFixedPt
  change step ω H L (extend G) x = G (projIcc 0 d hd x)
  rw [projIcc_of_mem hd hx]
  exact DFunLike.congr_fun h ⟨x,hx⟩

/-- `lem:flat`. Explicit geometric error for iteration starting at
zero in the normalized variable. This estimate has the same constant
at every parameter if the displayed bounds are uniform. -/
theorem iterate_bound (hω : 0 < ω.re) (hL : 0 < L)
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 d ×ˢ Icc 0 1))
    (hB : 0 ≤ B) (hb : ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, ‖H x t‖ ≤ B)
    (hk : ‖ω‖/(1+ω.re) + B*(2/L) ≤ κ) {g : ℝ → ℂ} {N : ℝ} (hN : 0 ≤ N)
    (hg : ContinuousOn g (Icc 0 d)) (he : ∀ x ∈ Icc 0 d, step ω H L g x = g x)
    (hn : ∀ x ∈ Icc 0 d, ‖g x‖ ≤ N) (j : ℕ) :
    ContinuousOn ((step ω H L)^[j] 0) (Icc 0 d) ∧
      ∀ x ∈ Icc 0 d, ‖(step ω H L)^[j] 0 x - g x‖ ≤ κ^j * N := by
  have hκ : 0 ≤ κ := le_trans (by positivity) hk
  induction j with
  | zero =>
    refine ⟨continuousOn_const,fun x hx => ?_⟩
    simpa using hn x hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨step_continuous _ hω hH ih.1,fun x hx => ?_⟩
    rw [← he x hx,pow_succ',mul_assoc]
    exact (step_diff hω hL hH hB hb ih.1 hg (by positivity : 0 ≤ κ^j*N) ih.2 hx).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))

end CLRT.Volterra
