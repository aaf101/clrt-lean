module

public import CLRT.SpectralSignEnergy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Scale.Sign

variable {C d M lam : ℝ} {g : ℝ → ℝ}

private def E (g : ℝ → ℝ) (lam x : ℝ) := (deriv g x)^2 + 2*lam*(g x)^2

private theorem deriv_E (hg : ContDiff ℝ 2 g) {x : ℝ}
    (he : deriv (deriv g) x - x * deriv g x = -2 * lam * g x) :
    HasDerivAt (E g lam) (2*x*(deriv g x)^2) x := by
  have h := ((hg.differentiable_deriv_two x).hasDerivAt.fun_pow 2).add
    (((hg.differentiable (by norm_num) x).hasDerivAt.fun_pow 2).const_mul (2*lam))
  convert h using 1
  · rfl
  norm_num
  linear_combination -2*deriv g x*he

/-- An interior zero is simple. The quantity E starts strictly positive
and has nonnegative derivative throughout the positive half interval. -/
private theorem simple_zero (hg : ContDiff ℝ 2 g) (hlam : 0 < lam)
    (h0 : g 0 = 1) (hlf : deriv g 0 = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    {z : ℝ} (hz : z ∈ Ioo (0:ℝ) C) (h : g z = 0) :
    deriv g z ≠ 0 := by
  have hd := hg.continuous_deriv (by norm_num)
  have hc := hg.continuous
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (E g lam)
    (fun y => 2*y*(deriv g y)^2) hz.1 (by unfold E; fun_prop)
    (fun y hy => deriv_E hg (he y ⟨hy.1.le,(hy.2.trans hz.2).le⟩))
  have hx₀ : 0 ≤ 2*x*(deriv g x)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) hx.1.le) (sq_nonneg _)
  intro hn
  simp only [E,h0,hlf,h,hn,sub_zero,zero_pow (by decide : 2 ≠ 0),one_pow,
    mul_zero,mul_one,zero_add,zero_sub] at hx'
  have har := (le_div_iff₀ hz.1).mp (hx₀.trans_eq hx')
  linarith


private theorem interior_ne (hd : d ∈ Ioo (0:ℝ) 1) (hl : 1 + 2*lam < M)
    (hg : ContDiff ℝ 2 g) (h0 : g 0 = 1) (hlf : deriv g 0 = 0) (hr : g C = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    (ha : ∀ z ∈ Icc (0:ℝ) d, g z = 0 → gapInequality M g 0 z)
    (hb : ∀ z ∈ Icc d C, g z = 0 → g C = 0 → gapInequality M g z C)
    (hlam : 0 < lam) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) C) : g z ≠ 0 := by
  intro h
  rcases le_total z d with hu|hu
  · have hp := energy_pos hz.1 hg.continuous (left_mem_Icc.mpr hz.1.le)
      (h0.trans_ne one_ne_zero)
    exact no_gap hl hz.1.le (.inl hp)
      (energy_identity hg he le_rfl hz.1.le hz.2.le (.inr hlf) h)
      (ha z ⟨hz.1.le,hu⟩ h)
  · have hp := energy_pos hz.2 (hg.continuous_deriv (by norm_num))
      (left_mem_Icc.mpr hz.2.le) (simple_zero hg hlam h0 hlf he hz h)
    exact no_gap hl hz.2.le (.inr hp)
      (energy_identity hg he (hd.1.le.trans hu) hz.2.le le_rfl (.inl h) hr)
      (hb z ⟨hu,hz.2.le⟩ h hr)

/-- The two variational bounds exclude every interior zero. Continuity
then propagates the positive sign of the normalization. -/
theorem interior_pos (hd : d ∈ Ioo (0:ℝ) 1) (hl : 1 + 2*lam < M)
    (hg : ContDiff ℝ 2 g) (h0 : g 0 = 1) (hlf : deriv g 0 = 0) (hr : g C = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    (ha : ∀ z ∈ Icc (0:ℝ) d, g z = 0 → gapInequality M g 0 z)
    (hb : ∀ z ∈ Icc d C, g z = 0 → g C = 0 → gapInequality M g z C)
    (hlam : 0 < lam) : ∀ x ∈ Ioo (0:ℝ) C, 0 < g x := by
  intro x hx
  by_contra! hn
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc' hx.1.le hg.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (g x) (g 0) from ⟨hn,by rw [h0];exact zero_le_one⟩)
  have hz' : 0 < z := hz.1.lt_of_ne fun heq => by rw [← heq,h0] at h; exact one_ne_zero h
  exact interior_ne hd hl hg h0 hlf hr he ha hb hlam z ⟨hz',hz.2.trans_lt hx.2⟩ h

end CLRT.Scale.Sign

