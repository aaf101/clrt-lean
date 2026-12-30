module

public import CLRT.VolterraIntegralMoment
import Mathlib.Tactic.GCongr

/-!
# Higher rows in the Volterra system

For a partial system ending at N, employ the same exponential
weight for all its rows. Iteration on the infinite triangular array
automatically gives consistency of all partial systems.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Finset intervalIntegral
namespace CLRT.Volterra

/-- The signed kernel for positive rows, with the diagonal normalization
of `eq:volterra` absorbed into its columns. -/
abbrev Rows := ℕ → ℕ → ℝ → ℝ → ℂ

/-- A row-sum majorant after combining the estimates for the change
of scale and the normalized convolution kernels in `lem:flat`. -/
def RowBound (K : Rows) (d C δ : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1,
    ∑ m ∈ range (n+1), ‖K n m x t‖ ≤ C * Real.sqrt n *
      Real.exp ((δ * n + C * Real.sqrt n) * x * (1-t))

/-- A common weight for the first N rows, including the given zeroth row. -/
def weight (δ L : ℝ) (N : ℕ) (x : ℝ) :=
  Real.exp ((δ*N + L*Real.sqrt N) * x)

/-- The linear part of the higher-row equations in `lem:flat`. -/
def applyRows (K : Rows) (ω : ℂ) (b : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :=
  if n = 0 then 0 else
    (x:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) *
      ∑ m ∈ range (n+1), K n m x t * b m (t*x)

variable {K : Rows} {ω : ℂ} {d C δ L M a x t : ℝ} {n N : ℕ} {b : ℕ → ℝ → ℂ}

theorem weight_one (hδ : 0 ≤ δ) (hL : 0 ≤ L) (N : ℕ) (hx : 0 ≤ x) :
    1 ≤ weight δ L N x := Real.one_le_exp_iff.mpr (by positivity)

private theorem row_max (h : RowBound K d C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ m ∈ range (n+1), ‖K n m x t‖ ≤ C * Real.sqrt N *
      Real.exp ((δ * N + C * Real.sqrt N) * x * (1-t)) := by
  have ht' := sub_nonneg.mpr ht.2
  have hx' := hx.1
  refine (h n hn x hx t ht).trans ?_
  gcongr

theorem scaled_mem (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) : t*x ∈ Icc 0 d :=
  ⟨mul_nonneg ht.1 hx.1,(mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

private theorem row_point (h : RowBound K d C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1)
    (hM : 0 ≤ M) (hb : ∀ m ≤ N, ∀ u ∈ Icc 0 d, ‖b m u‖ ≤ M * weight δ L N u) :
    ‖∑ m ∈ range (n+1), K n m x t * b m (t*x)‖ ≤
      C * Real.sqrt N * M * weight δ L N x *
        Real.exp (-(L-C)*(Real.sqrt N*x)*(1-t)) := by
  calc
    _ ≤ ∑ m ∈ range (n+1), ‖K n m x t‖ * (M * weight δ L N (t*x)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro m hm
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hb m (le_trans (Nat.lt_succ_iff.mp (mem_range.mp hm)) hN) _ (scaled_mem hx ht))
        (norm_nonneg _)
    _ ≤ C * Real.sqrt N * Real.exp ((δ*N+C*Real.sqrt N)*x*(1-t)) *
        (M * weight δ L N (t*x)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (row_max h hC hδ hn hN hx ht)
        (mul_nonneg hM (Real.exp_pos _).le)
    _ = _ := by
      unfold weight
      rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (C * Real.sqrt N * M), ← Real.exp_add]
      ring_nf

private theorem row_norm (h : RowBound K d C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hn : 1 ≤ n) (hN : n ≤ N) (hx : x ∈ Icc 0 d)
    (ha : 0 < a) (hω : a ≤ ω.re)
    (hM : 0 ≤ M) (hb : ∀ m ≤ N, ∀ u ∈ Icc 0 d, ‖b m u‖ ≤ M * weight δ L N u) :
    ‖applyRows K ω b n x‖ ≤ x * (C * Real.sqrt N * M * weight δ L N x *
      ∫ t in (0:ℝ)..1, t^(ω.re-1) * Real.exp (-(L-C)*(Real.sqrt N*x)*(1-t))) := by
  have hp := hx.1
  rw [applyRows,ite_eq_right (Nat.ne_of_gt hn),norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,
    ← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hp
  have hi := intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < ω.re-1)
  have hc : Continuous (fun t : ℝ => Real.exp (-(L-C)*(Real.sqrt N*x)*(1-t))) := by fun_prop
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((hi.mul_continuousOn hc.continuousOn).const_mul _)
  filter_upwards with t ht
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re]
  refine (mul_le_mul_of_nonneg_left (row_point h hC hδ hn hN hx (Ioc_subset_Icc_self ht)
    hM hb) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
  ring

/-- The weight is chosen once for all finite prefixes. -/
def speed (C a : ℝ) := C + 2*C*(1+1/a)

theorem speed_pos (hC : 0 < C) (ha : 0 < a) : 0 < speed C a := by
  unfold speed
  positivity

/-- `lem:flat`. In the norm for any finite prefix, the linear part
contracts by at least one half, uniformly over all parameters. -/
theorem row_contraction (h : RowBound K d C δ) (hC : 0 < C) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hω : a ≤ ω.re) (hM : 0 ≤ M)
    (hb : ∀ m ≤ N, ∀ u ∈ Icc 0 d, ‖b m u‖ ≤ M * weight δ (speed C a) N u)
    (hN : n ≤ N) (hx : x ∈ Icc 0 d) :
    ‖applyRows K ω b n x‖ ≤ M*(1/2) * weight δ (speed C a) N x := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [hn,applyRows,ite_eq_left rfl,norm_zero]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hs : C < speed C a := lt_add_of_pos_right _ (by positivity)
  have hi := scaled_bound ha hω (mul_nonneg (Real.sqrt_nonneg (N:ℝ)) hx.1) hs
  have hp := mul_le_mul_of_nonneg_left hi (show 0 ≤ C * M * weight δ (speed C a) N x from
    mul_nonneg (by positivity) (Real.exp_pos _).le)
  refine (row_norm h hC.le hδ hn hN hx ha hω hM hb).trans ?_
  refine le_trans (le_of_eq ?_) (hp.trans_eq ?_)
  · ring
  · unfold speed
    rw [add_sub_cancel_left]
    field_simp

end CLRT.Volterra
