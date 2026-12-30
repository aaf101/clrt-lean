module
public import CLRT.PosteriorChord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Width and height of the posterior improvement region in Appendix G (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {r a z M H E θ : ℝ}

private theorem cosh_bounds (ha : 0 < a) (hx : 0 ≤ r) (hr : r ≤ z) (hz : z ≤ M) :
    a^2*(z^2-r^2)/2 ≤ cosh (a*z)-cosh (a*r) ∧
    cosh (a*z)-cosh (a*r) ≤ a^2*M*(exp (a*M)*(z-r)) := by
  have h₁ := mul_le_mul_of_nonneg_left hr ha.le
  have h₂ := mul_nonneg ha.le hx
  have h₃ : |a*r| ≤ |a*z| := by rwa [abs_of_nonneg h₂,abs_of_nonneg (h₂.trans h₁)]
  refine ⟨?_,(cosh_square_upper _ _ h₃).trans ?_⟩
  · simpa only [mul_pow,mul_sub] using cosh_square_gap _ _ h₃
  rw [abs_of_nonneg (h₂.trans h₁),show a^2*M*(exp (a*M)*(z-r)) =
    (a^2*M*(z-r))*exp (a*M) by ring]
  have hh : ((a*z)^2-(a*r)^2)/2 ≤ a^2*M*(z-r) := by
    linarith only [mul_le_mul_of_nonneg_left
      (show z+r ≤ 2*M by linarith) (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hr))]
  exact mul_le_mul hh (exp_le_exp.mpr (by gcongr)) (exp_pos _).le
    (mul_nonneg (mul_nonneg (sq_nonneg a) (hx.trans (hr.trans hz))) (sub_nonneg.mpr hr))

private theorem from_sign (ha : 0 < a) (hz : 0 < z)
    (hr : r ∈ Icc (0:ℝ) M) (ht : exp (a*M)*|θ-z| ≤ E)
    (hH : |H - cosh (a*r)| ≤ a^2*E)
    (hg : (r ≤ θ ∧ cosh (a*z) < H) ∨ (θ ≤ r ∧ H < cosh (a*z))) :
    exp (a*M)*|r-z| ≤ E ∨ |cosh (a*r) - cosh (a*z)| ≤ a^2 * E := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hH
  rcases hg with ⟨h,h'⟩|⟨h,h'⟩
  · rcases le_total z r with he|he
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr he)]
      exact (mul_le_mul_of_nonneg_left (show r-z ≤ |θ-z| by linarith [le_abs_self (θ-z)])
        (exp_pos _).le).trans ht
    right
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (cosh_strictMonoOn.monotoneOn (mul_nonneg ha.le hr.1) (mul_nonneg ha.le hz.le) (by gcongr)))]
    linarith
  rcases le_total r z with he|he
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    exact (mul_le_mul_of_nonneg_left (show -(r-z) ≤ |θ-z| by linarith [neg_le_abs (θ-z)])
      (exp_pos _).le).trans ht
  right
  rw [abs_of_nonneg (sub_nonneg.mpr
    (cosh_strictMonoOn.monotoneOn (mul_nonneg ha.le hz.le) (mul_nonneg ha.le hr.1) (by gcongr)))]
  linarith

private theorem two_sided (ha : 0 < a) (hz : 0 < z) (hM : z ≤ M)
    (hr : r ∈ Icc (0:ℝ) M) :
    a^2*z/2*|r-z| ≤ |cosh (a*r)-cosh (a*z)| ∧
    |cosh (a*r)-cosh (a*z)| ≤ a^2*M*(exp (a*M)*|r-z|) := by
  rcases le_total r z with h|h
  · obtain ⟨hl,hh⟩ := cosh_bounds ha hr.1 h hM
    rw [abs_sub_comm r,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (cosh _),
      abs_of_nonneg (sub_nonneg.mpr (cosh_strictMonoOn.monotoneOn
        (mul_nonneg ha.le hr.1) (mul_nonneg ha.le hz.le) (by gcongr)))]
    refine ⟨le_trans ?_ hl,hh⟩
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hr.1) (sub_nonneg.mpr h)]
  obtain ⟨hl,hh⟩ := cosh_bounds ha hz.le h hr.2
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (cosh_strictMonoOn.monotoneOn
      (mul_nonneg ha.le hz.le) (mul_nonneg ha.le hr.1) (by gcongr)))]
  refine ⟨le_trans ?_ hl,hh⟩
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hr.1) (sub_nonneg.mpr h)]

/-- Appendix G, `eq:fisher`. If the conditional contribution is positive,
the distance to the limiting cutoff and the likelihood gap are both small. -/
theorem positive_strip (ha : 0 < a) (hz : 0 < z) (hM : z ≤ M)
    (hr : r ∈ Icc (0:ℝ) M) (ht : exp (a*M)*|θ-z| ≤ E)
    (hH : |H - cosh (a*r)| ≤ a^2*E)
    (hg : (r ≤ θ ∧ cosh (a*z) < H) ∨ (θ ≤ r ∧ H < cosh (a*z))) :
    |r-z| ≤ (1+2/z)*E ∧ |H-cosh (a*z)| ≤ (2+M)*a^2*E := by
  have hm := hz.trans_le hM
  have he := (mul_nonneg (exp_pos _).le (abs_nonneg _)).trans ht
  obtain ⟨hl,hh⟩ := two_sided ha hz hM hr
  have ht' := (abs_sub_le H (cosh (a*r)) (cosh (a*z))).trans (add_le_add hH le_rfl)
  rcases from_sign ha hz hr ht hH hg with h|h
  · have h₁ := (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg ha.le hm.le))).trans h
    have h₂ := hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
    exact ⟨h₁.trans (le_mul_of_one_le_left he (le_add_of_nonneg_right (by positivity))),
      by linarith only [ht',h₂,mul_nonneg (sq_nonneg a) he]⟩
  have h₁ : |r-z| ≤ (2/z)*E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hz]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [hl,h]
  rw [add_mul,one_mul]
  exact ⟨h₁.trans (le_add_of_nonneg_left he),
    by linarith only [ht',h,mul_nonneg (mul_nonneg hm.le (sq_nonneg a)) he]⟩

/-- The remaining region in Appendix G.1. A gain beyond M forces
a large tangential component, by Jensen's lower bound for H. -/
theorem far {V D l δ : ℝ} (ha : 0 < a) (hz : 0 < z) (hM : z+1/2 < (1-δ^2/2)*M)
    (hM' : 0 < M) (hr : M < r) (hV : V ≤ δ^2)
    (hj : cosh (a*((1-V/2)*r-D*l)) ≤ H) (hH : H < cosh (a*z)) :
    1/2 < D*l ∧ 1 ≤ 4*D^2*l^2 := by
  have hi := cosh_lt_cosh.mp (hj.trans_lt hH)
  rw [abs_of_pos (mul_pos ha hz)] at hi
  have hl := lt_of_le_of_lt (le_abs_self _) hi
  have ht := lt_of_mul_lt_mul_left hl ha.le
  have hv : 0 < 1-δ^2/2 := pos_of_mul_pos_left (by linarith : 0 < (1-δ^2/2)*M) hM'.le
  have h : 1/2 < D*l := by
    linarith only [ht,hM,mul_le_mul_of_nonneg_right hV (hM'.trans hr).le,
      mul_lt_mul_of_pos_left hr hv]
  exact ⟨h,by nlinarith [sq_nonneg (D*l-1/2)]⟩
end CLRT.Fisher.Posterior
