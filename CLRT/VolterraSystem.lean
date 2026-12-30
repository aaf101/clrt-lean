module

public import CLRT.VolterraRowSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous solution of all higher rows in `lem:flat`

Given a continuous zeroth row, the higher equations have the same
solution whether iterated together or on finite prefixes. An explicit
Neumann series is useful for holomorphic dependence on parameters.
-/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra

/-- Hypotheses on the normalized kernels in `eq:volterra` after
the separate solution for the zeroth row. -/
structure Controlled (K : Rows) (ω : ℂ) (g : ℝ → ℂ) (d C δ a M : ℝ) : Prop where
  cpos : 0 < C
  dnonneg : 0 ≤ δ
  apos : 0 < a
  omega : a ≤ ω.re
  mnonneg : 0 ≤ M
  seed : ContinuousOn g (Icc 0 d)
  seed_bound : ∀ x ∈ Icc 0 d, ‖g x‖ ≤ M
  cont : RowContinuous K d
  rows : RowBound K d C δ

/-- Neumann expansion starting from the supplied row. -/
def term (K : Rows) (ω : ℂ) (g : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0 => fun n x => if n = 0 then g x else 0
  | j+1 => applyRows K ω (term K ω g j)

def solve (K : Rows) (ω : ℂ) (g : ℝ → ℂ) (n : ℕ) (x : ℝ) :=
  ∑' j, term K ω g j n x

variable {ω : ℂ} {d C δ a M x : ℝ} {K : Rows} {g : ℝ → ℂ}
variable (h : Controlled K ω g d C δ a M)
include h

theorem Controlled.continuous_term (j n : ℕ) :
    ContinuousOn (term K ω g j n) (Icc 0 d) := by
  induction j generalizing n with
  | zero =>
    rw [term]
    by_cases hn : n = 0
    · simpa only [hn,ite_true] using h.seed
    · simp only [ite_eq_right hn]
      exact continuousOn_const
  | succ j ih =>
    rw [term]
    exact continuous_rows (h.apos.trans_le h.omega) h.cont ih n

theorem Controlled.term_bound {n N : ℕ} (j : ℕ) (hn : n ≤ N) (hx : x ∈ Icc 0 d) :
    ‖term K ω g j n x‖ ≤ M*(1/2)^j * weight δ (speed C a) N x := by
  induction j generalizing n x with
  | zero =>
    rw [term,pow_zero,mul_one]
    refine le_trans ?_ (le_mul_of_one_le_right h.mnonneg
      (weight_one h.dnonneg (speed_pos h.cpos h.apos).le N hx.1))
    dsimp only
    split
    · exact h.seed_bound x hx
    · simpa using h.mnonneg
  | succ j ih =>
    rw [term,pow_succ,← mul_assoc M]
    exact row_contraction h.rows h.cpos h.dnonneg h.apos h.omega
      (mul_nonneg h.mnonneg (by positivity)) (fun m hm y hy => ih hm hy) hn hx

theorem Controlled.uniform_term {n N : ℕ} (j : ℕ) (hn : n ≤ N) (hx : x ∈ Icc 0 d) :
    ‖term K ω g j n x‖ ≤ M*(1/2)^j * weight δ (speed C a) N d := by
  refine (h.term_bound j hn hx).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg h.mnonneg (by positivity)))
  have hδ := h.dnonneg
  have hs := speed_pos h.cpos h.apos
  unfold weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by positivity))

omit h in
private theorem geometric (M W : ℝ) :
    HasSum (fun j : ℕ => M*(1/2)^j*W) (M*2*W) := by
  have h₁ := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at h₁
  exact (h₁.mul_left M).mul_right W

theorem Controlled.series (n : ℕ) (hx : x ∈ Icc 0 d) :
    HasSum (fun j => term K ω g j n x) (solve K ω g n x) :=
  (Summable.of_norm_bounded (geometric M (weight δ (speed C a) n x)).summable
    (fun j => h.term_bound j le_rfl hx)).hasSum

theorem Controlled.solve_bound (n : ℕ) (hx : x ∈ Icc 0 d) :
    ‖solve K ω g n x‖ ≤ M*2 * weight δ (speed C a) n x :=
  (h.series n hx).norm_le_of_bounded (geometric M _)
    (fun j => h.term_bound j le_rfl hx)

theorem Controlled.continuous_solve (n : ℕ) :
    ContinuousOn (solve K ω g n) (Icc 0 d) :=
  continuousOn_tsum (fun j => h.continuous_term j n)
    (geometric M (weight δ (speed C a) n d)).summable
    (fun j _ hx => h.uniform_term j le_rfl hx)

/-- `eq:volterra`. The sum has the prescribed zeroth row and satisfies
every equation simultaneously. -/
theorem Controlled.equation (n : ℕ) (hx : x ∈ Icc 0 d) :
    solve K ω g n x = applyRows K ω (solve K ω g) n x + if n = 0 then g x else 0 := by
  have hs := applyRows_sum (n := n) (h.apos.trans_le h.omega) h.cont h.continuous_term
    (geometric M (weight δ (speed C a) n d)).summable
    (fun j _ hm _ hy => h.uniform_term j hm hy)
    (fun m _ _ hy => h.series m hy) hx
  have he : HasSum (fun j => term K ω g (j+1) n x) (applyRows K ω (solve K ω g) n x) := by
    simpa only [term] using hs
  have he' := (hasSum_nat_add_iff (f := fun j => term K ω g j n x) 1).mp he
  simpa only [Finset.sum_range_one,term] using (h.series n hx).unique he'

theorem Controlled.zeroth (hx : x ∈ Icc 0 d) : solve K ω g 0 x = g x := by
  simpa [applyRows] using h.equation 0 hx

theorem Controlled.at_origin {n : ℕ} (hd : 0 ≤ d) (hn : 0 < n) : solve K ω g n 0 = 0 := by
  simpa [applyRows,hn.ne'] using h.equation n ⟨le_rfl,hd⟩

end CLRT.Volterra
