module

public import CLRT.SaddleFixed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}


theorem Window.center_real (h : Window b r M x p a) :
    ((p x).re:ℂ) = p x ∧ ((a x).re:ℂ) = a x ∧
    ((deriv p x).re:ℂ) = deriv p x ∧
    b ≤ (a x).re ∧ b ≤ (deriv p x).re := by
  have hr := h.radius
  have hx : (x:ℂ) ∈ closedBall (x:ℂ) (2*r) := mem_closedBall_self (by positivity)
  have hh := h.real _ hx
  have he : (coeff p x 1).im = 0 := by
    apply coeff_real (h.phase _ hx)
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually
      (closedBall_mem_nhds (x:ℂ) (by positivity : 0 < 2*r))] with y hy
    exact (h.real _ hy).1
  refine ⟨Complex.ext rfl hh.1.symm,Complex.ext rfl hh.2.1.symm,
    Complex.ext rfl ?_,hh.2.2⟩
  simpa [coeff] using he.symm

theorem Window.fixed_positive (h : Window b r M x p a) (hP : threshold r M ≤ P)
    (hj : errorCost r M / P < b * b^j / (j.factorial:ℝ)) :
    0 < (coeff (kernel p a P) x j).re := by
  have hp := h.power_pos hP
  have hb := h.lower
  obtain ⟨hp',ha',hd,ha,hd'⟩ := h.center_real
  have hh := (Complex.abs_re_le_norm _).trans (h.fixed_order hP j)
  rw [Complex.sub_re,← hp',← ha',← hd,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_exp,
    Complex.div_ofReal_re,Complex.div_natCast_re,Complex.ofReal_re] at hh
  have hl : errorCost r M * P^j / P < (a x).re * (P*(deriv p x).re)^j / (j.factorial:ℝ) := by
    calc
      _ = (errorCost r M / P) * P^j := by ring
      _ < (b * b^j / (j.factorial:ℝ)) * P^j :=
        mul_lt_mul_of_pos_right hj (by positivity)
      _ = b * (P*b)^j / (j.factorial:ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hb.le.trans ha
  apply (div_pos_iff_of_pos_right (Real.exp_pos (P*(p x).re))).mp
  linarith only [(abs_le.mp hh).1,hl]

/-- Uniform positivity in `lem:singularity`, using the saddle estimate
for growing orders and the fixed-order expansion for all other orders. -/
theorem positive (hb : 0 < b) (hr : 0 < r) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x P : ℝ} {p a : ℂ → ℂ}, Window b r M x p a →
      ∀ j : ℕ, K*j ≤ P → 0 < (coeff (kernel p a P) x j).re := by
  obtain ⟨K,hK,j₀,hpos⟩ := large_order hb hr hM
  have hh : ∀ᶠ P : ℝ in atTop, ∀ j ∈ Iio j₀,
      errorCost r M / P < b*b^j / (j.factorial:ℝ) := by
    rw [eventually_all_finite (finite_Iio j₀)]
    intro j _
    have h0 : 0 < b*b^j / (j.factorial:ℝ) := by positivity
    exact (tendsto_id.const_div_atTop (errorCost r M)).eventually (gt_mem_nhds h0)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hh.and (eventually_ge_atTop (threshold r M)))
  refine ⟨max K L,lt_max_of_lt_left hK,?_⟩
  intro x P p a h j hj
  by_cases hz : j = 0
  · subst j
    obtain ⟨hp',ha',_,ha,_⟩ := h.center_real
    simp only [coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,kernel]
    rw [← hp',← ha',← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.re_ofReal_mul,
      Complex.ofReal_re]
    exact mul_pos (hb.trans_le ha) (Real.exp_pos _)
  rcases lt_or_ge j j₀ with hs|hs
  · have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hl : L ≤ P := (le_max_right K L).trans
      ((le_mul_of_one_le_right (le_max_of_le_left hK.le) h₁).trans hj)
    exact h.fixed_positive (hL _ hl).2 ((hL _ hl).1 j hs)
  · exact hpos h j hs ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hj)

theorem Node.B_eq (D : Node b r M) :
    (D.B:ℂ) = (D.j:ℂ) + D.P*D.ρ^2*deriv (deriv D.p) D.base := by
  rw [Node.B]
  push_cast
  rw [D.second_real,coeff,show 2 = 1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one]
  norm_num [Nat.factorial]
  ring

end CLRT.Saddle

