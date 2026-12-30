module

public import CLRT.VolterraKernel
public import CLRT.VolterraSystem
public import CLRT.AngularTransportBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The triangular system for the moving cutoff

The first diagonal entry is singular at zero. Leave that row unscaled
and normalize only the positive columns.
-/

@[expose] public section
noncomputable section
open Set CLRT.Kummer
open Finset (range mem_range)
namespace CLRT.Volterra

/-- The diagonal multiplier in the definition of b in `lem:flat`. -/
def diag (s l c : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 1 else M (s+m) (l*c/2)

/-- The normalized column at real lag r. -/
def column (F : ℂ → ℂ) (s l c : ℂ) (m : ℕ) (r : ℝ) :=
  kernel_M F s l c m r / diag s l c m

/-- `eq:volterra` after setting b₀ = w₀ and bₙ = Mₙ wₙ for n ≥ 1. -/
def movingRows (F : ℂ → ℂ) (s L c : ℂ) : Rows := fun n m x t =>
  -transport s (L-x) (↑((1-t)*x):ℂ) m (n-m) * column F s (L-↑(t*x)) c m ((1-t)*x)

variable {F : ℂ → ℂ} {s l c L : ℂ} {B P d x r a δ : ℝ} {n m : ℕ}

def KernelBound (F : ℂ → ℂ) (s l c : ℂ) (B r : ℝ) : Prop :=
  ‖kernel_M F s l c 0 r‖ ≤ B ∧
    ∀ m : ℕ, 1 ≤ m → ‖kernel_M F s l c m r‖ ≤
      B * Real.sqrt m * Real.exp (B * Real.sqrt m * ‖(r:ℂ)‖) * ‖M (s+m) (l*c/2)‖

private theorem column_estimate (hb : KernelBound F s l c B r) (hB : 0 < B)
    (hr : 0 ≤ r) (hn : 1 ≤ n) (hm : m ≤ n) :
    ‖column F s l c m r‖ ≤ B * Real.sqrt n * Real.exp (B * Real.sqrt n * r) := by
  rw [column,norm_div,diag]
  split
  next h =>
    subst m
    rw [norm_one,div_one]
    have h₁ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    exact hb.1.trans ((le_mul_of_one_le_right hB.le h₁).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))
  next h =>
    have hv := hb.2 m (Nat.one_le_iff_ne_zero.mpr h)
    rw [Complex.norm_of_nonneg hr] at hv
    refine (div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_)
    exact hv.trans (by gcongr)

/-- Explicit hypotheses on a scale in the common complex neighborhood. -/
structure ScaleBound (F : ℂ → ℂ) (s L c : ℂ) (d B P a δ : ℝ) : Prop where
  bpos : 0 < B
  pone : 1 ≤ P
  apos : 0 < a
  real_lower : a + d ≤ L.re
  imag : |L.im| ≤ δ
  binomial : ‖s+1/2‖ ≤ 1
  prefactor : ∀ x ∈ Icc 0 d, ∀ r ∈ Icc 0 x, ‖((L-x)/(L-x+r))^s‖ ≤ P
  kernels : ∀ x ∈ Icc 0 d, ∀ r ∈ Icc 0 d, KernelBound F s (L-x) c B r

private theorem lag_mem {t : ℝ} (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*x ∈ Icc 0 x :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.2) hx.1,
   mul_le_of_le_one_left hx.1 (sub_le_self _ ht.1)⟩

private theorem row_product_bound (h : ScaleBound F s L c d B P a δ)
    (hn : 1 ≤ n) (hx : x ∈ Icc 0 d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ m ∈ range (n+1), ‖movingRows F s L c n m x t‖ ≤
      P * Real.exp (δ^2 * n * ((1-t)*x) / (2*a^3)) *
        (B * Real.sqrt n * Real.exp (B * Real.sqrt n * ((1-t)*x))) := by
  have hr := lag_mem hx ht
  have hl : a ≤ (L-x).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [hx.2,h.real_lower]
  have hi : |(L-x).im| ≤ δ := by simpa using h.imag
  have hs := transport_bound h.binomial h.apos hl hi hr.1 n
  have hb := h.kernels _ (scaled_mem hx ht) _ ⟨hr.1,hr.2.trans hx.2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right (h.prefactor x hx _ hr) (Real.exp_pos _).le))
    (mul_nonneg (mul_nonneg h.bpos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun m hm => ?_)
  rw [movingRows,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left
    (column_estimate (m := m) hb h.bpos hr.1 hn (Nat.lt_succ_iff.mp (mem_range.mp hm))) (norm_nonneg _)

/-- `lem:flat`. Normalization cancels the Kummer growth factor. The
coefficient of n in the exponential is quadratic in the strip width. -/
theorem ScaleBound.row_bound (h : ScaleBound F s L c d B P a δ) :
    RowBound (movingRows F s L c) d (P*B) (δ^2/(2*a^3)) := by
  intro n hn x hx t ht
  refine (row_product_bound h hn hx ht).trans ?_
  have hb := h.bpos
  have hp := zero_lt_one.trans_le h.pone
  rw [mul_mul_mul_comm P,← Real.exp_add,← mul_assoc P B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have he : B ≤ P*B := le_mul_of_one_le_left hb.le h.pone
  rw [show δ^2 * ↑n * ((1-t)*x) / (2*a^3) + B * Real.sqrt n * ((1-t)*x) =
    (δ^2/(2*a^3) * n + B*Real.sqrt n) * x * (1-t) by ring]
  have hx' := hx.1
  have ht' := sub_nonneg.mpr ht.2
  gcongr

end CLRT.Volterra
