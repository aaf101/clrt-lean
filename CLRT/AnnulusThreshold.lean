module
public import CLRT.AnnulusRoot
import all CLRT.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Appendix F.1 of `sec:rapid`, the exceptional first coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


private theorem first_negative {a : ℝ} (ha : 0 < a) : deriv (coeff 1 0) a < 0 := by
  have h : StrictMonoOn (fun x : ℝ => x*cosh x - sinh x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    rw [interior_Ici]
    intro x hx
    have hx' : 0 < x := hx
    have hd := (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).deriv
    simp only [Pi.mul_def,Pi.sub_def,one_mul,add_sub_cancel_left] at hd
    rw [hd]
    exact mul_pos hx' (sinh_pos_iff.2 hx')
  have hh : sinh a < a*cosh a := by
    simpa using h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha
  have e : deriv (coeff 1 0) = deriv (fun x => Scalar.ratio x 1) := by
    rw [coeff]; exact funext fun _ => deriv_sub_const 1
  rw [e,Rates.derivative_ratio]
  apply mul_neg_of_pos_of_neg (exp_pos _)
  simp only [mul_one]
  linarith

theorem first_positive {a : ℝ} (ha : 0 < a) : 0 < coeff 1 1 a := by
  change 0 < coeff 1 (0+1) a
  rw [coeff]
  simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub,div_one,neg_pos]
  exact mul_neg_of_pos_of_neg (half_pos ha) (first_negative ha)

theorem positive_point {f : ℝ → ℝ} {p : ℝ} (hc : Continuous f)
    (hi : IntegrableOn (fun a => f a * weight p a) (Ioi 0))
    (hn : 0 ≤ ∫ a in Ioi (0:ℝ), f a * weight p a)
    (hne : ¬ ∀ a, 0 < a → f a = 0) : ∃ a, 0 < a ∧ 0 < f a := by
  by_contra! hh
  have hg : ∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ -(f a * weight p a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hh a ha) (rpow_nonneg
      (show 0 < a from ha).le _))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hg hi.neg).1
    (le_antisymm (by rw [integral_neg]; exact neg_nonpos.mpr hn) (integral_nonneg_of_ae hg))
  have he : f =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun _ => 0) := by
    filter_upwards [hz,ae_restrict_mem measurableSet_Ioi] with a h ha
    have h' : 0 < weight p a := rpow_pos_of_pos ha _
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_right h'.ne'
  exact hne fun _ ha => Measure.eqOn_of_ae_eq he hc.continuousOn continuousOn_const
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) ha

/-- At the threshold the integral I₂ is strictly negative, despite all moments
of the coefficients of order two and above vanishing there. -/
theorem threshold_negative : moment 1 2 0 < 0 := by
  have hc : Continuous (coeff 1 0) := continuous_iff_continuousAt.mpr fun a =>
    (analytic 1 0 a).continuousAt
  have hm : StrictAntiOn (coeff 1 0) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    rw [interior_Ici]
    exact fun _ ha => first_negative ha
  have hs {a : ℝ} (ha : 0 < a) : coeff 1 0 a < 0 := by
    have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha
    rwa [show coeff 1 0 0 = 0 by simp [coeff,Scalar.ratio]] at h
  apply lt_of_not_ge
  intro h
  obtain ⟨a,ha,hh⟩ := positive_point hc
    (moment_integrable (show OrderAtZero 1 4 from factor_four) (by norm_num : (0:ℝ)<2)
      (by norm_num) 0) h (fun h' => (hs zero_lt_one).ne (h' 1 zero_lt_one))
  exact (hs ha).not_gt hh

/-- A common positive density annihilates the indicated coefficients. -/
def Cancels (z p : ℝ) (j₀ : ℕ) : Prop :=
  ∀ j, j₀ ≤ j →
    IntegrableOn (fun a => coeff z j a * weight p a) (Ioi 0) ∧ moment z p j = 0

private theorem cancels_of_first {z p : ℝ} {m j₀ : ℕ}
    (h : OrderAtZero z m) (hp : 0 < p) (hl : p < m) (he : moment z p j₀ = 0) :
    Cancels z p j₀ := by
  intro j hj
  refine ⟨moment_integrable h hp hl j,?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    have hr := recursive_moment h hp hl j
    rw [ih,mul_zero] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left (by positivity)

theorem cancels_subcritical {z : ℝ} (hz : 1 < z) : ∃ p ∈ Ioo (0:ℝ) 2, Cancels z p 1 := by
  obtain ⟨p,hp,he⟩ := moment_root hz
  refine ⟨p,hp,?_⟩
  have h := cancels_of_first (order_two z) hp.1 (by exact_mod_cast hp.2) he
  exact fun j _ => h j (Nat.zero_le _ )

theorem cancels_threshold : Cancels 1 2 2 := by
  have h : OrderAtZero 1 4 := factor_four
  have hp : (0:ℝ) < 2 := by norm_num
  have hl : (2:ℝ) < ↑(4:ℕ) := by norm_num
  apply cancels_of_first h hp hl
  have he := recursive_moment h hp hl 1
  norm_num at he
  linarith

end CLRT.Annulus
