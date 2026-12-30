module

public import CLRT.VolterraWeightedAnalytic
public import CLRT.VolterraSystem
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Parameter dependence of the triangular system in `lem:flat`
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Finset (range mem_range)
namespace CLRT.Volterra

/-- Uniform hypotheses for all scales in one neighborhood. -/
structure Family (U : Set ℂ) (K : ℂ → Rows) (ω : ℂ → ℂ)
    (g : ℂ → ℝ → ℂ) (d C δ a M : ℝ) : Prop where
  opened : IsOpen U
  apos : 0 < a
  point : ∀ z ∈ U, Controlled (K z) (ω z) (g z) d C δ a M
  exponent : AnalyticOnNhd ℂ ω U
  seed : ∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => g z x) U
  kernel : ∀ n : ℕ, 1 ≤ n → ∀ m ≤ n, ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1,
    AnalyticOnNhd ℂ (fun z => K z n m x t) U

variable {U : Set ℂ} {K : ℂ → Rows} {ω : ℂ → ℂ} {g : ℂ → ℝ → ℂ}
  {d C δ a M x t : ℝ} {n : ℕ}
variable (h : Family U K ω g d C δ a M)
include h

private theorem action_bound (hn : 1 ≤ n) (hx : x ∈ Icc 0 d) (j : ℕ) :
    ∃ B : ℝ, ∀ z ∈ U, ∀ t ∈ Ioc (0:ℝ) 1,
      ‖∑ m ∈ range (n+1), K z n m x t * term (K z) (ω z) (g z) j m (t*x)‖ ≤ B := by
  refine ⟨C * Real.sqrt n * Real.exp ((δ*n+C*Real.sqrt n)*x) *
    (M*(1/2)^j * weight δ (speed C a) n d),?_⟩
  intro z hz t ht
  have p := h.point z hz
  have hC := p.cpos
  have hδ := p.dnonneg
  have hM := p.mnonneg
  have hx' := hx.1
  have ht' := Ioc_subset_Icc_self ht
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((p.rows n hn x hx t ht').trans ?_)
    (mul_nonneg (by positivity) (Real.exp_pos _).le))
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.uniform_term j (Nat.lt_succ_iff.mp (mem_range.mp hm))
      (scaled_mem hx ht')) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (sub_le_self _ ht'.1)))
      (by positivity)

theorem Family.analytic_term (j n : ℕ) (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => term (K z) (ω z) (g z) j n x) U := by
  induction j generalizing n x with
  | zero =>
    by_cases hn : n = 0
    · simpa only [term,hn,ite_true] using h.seed x hx
    · simp only [term,ite_eq_right hn]
      exact analyticOnNhd_const
  | succ j ih =>
    by_cases hn : n = 0
    · simp only [term,applyRows,hn,ite_true]
      exact analyticOnNhd_const
    have hn' := Nat.pos_of_ne_zero hn
    obtain ⟨B,hB⟩ := action_bound h hn' hx j
    simp only [term,applyRows,ite_eq_right hn]
    refine analyticOnNhd_const.mul (weighted_analytic h.opened h.apos h.exponent
      (fun z hz => (h.point z hz).omega)
      (f := fun z t => ∑ m ∈ range (n+1), K z n m x t * term (K z) (ω z) (g z) j m (t*x))
      ?_ ?_ hB)
    · intro z hz
      have p := h.point z hz
      exact (continuous_action p.cont (p.continuous_term j) n).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
    · intro t ht
      apply DifferentiableOn.analyticOnNhd _ h.opened
      apply DifferentiableOn.fun_sum
      intro m hm
      exact ((h.kernel n hn' m (Nat.lt_succ_iff.mp (mem_range.mp hm)) x hx t
        (Ioc_subset_Icc_self ht)).mul (ih m (scaled_mem hx (Ioc_subset_Icc_self ht)))).differentiableOn

/-- `lem:flat`. The Neumann series for any index is analytic in
the mixture scale on the same open set, independently of the index. -/
theorem Family.analytic_solve (n : ℕ) (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => solve (K z) (ω z) (g z) n x) U := by
  refine DifferentiableOn.analyticOnNhd ?_ h.opened
  exact Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j z => term (K z) (ω z) (g z) j n x)
    (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left M).mul_right
      (weight δ (speed C a) n d))
    (fun j => (h.analytic_term j n hx).differentiableOn) h.opened
    (fun j z hz => (h.point z hz).uniform_term j le_rfl hx)

end CLRT.Volterra
