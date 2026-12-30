module

public import CLRT.BoxCost
public import CLRT.ComparisonGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Metric
namespace CLRT.Scale

/-- The part of `eq:calibration-large` needed for the first continuation
in Appendix C. Only boundedness on a fixed disk and agreement with the
real inverse-axis cutoff are required at this point. -/
structure Window (n : ℕ) (α A b K : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (closedBall 0 b)
  ne : ∀ w ∈ closedBall (0:ℂ) b, F w ≠ 0
  bound : ∀ w ∈ closedBall (0:ℂ) b, ‖F w‖ ≤ K
  real : ∀ w : ℝ, |w| ≤ b → F w = ↑(axisCut n α (A^2*(1-w)))

def CalibrationWindow (n : ℕ) (α : ℝ) : Prop :=
  ∃ b K : ℝ, 0 < b ∧ 1 ≤ K ∧ ∀ᶠ A : ℝ in atTop, ∃ F, Window n α A b K F

/-- The two transfers in `sec:boundary` are made in opposite directions
between the actual centers, using the same null conditioning statistic. -/
def Boxes (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ τ η A : ℝ)
    (μ : FinitePrior Alt) (w : ℝ) : Prop :=
  let X := A^2*(1-w)
  let c := axisCut n α X
  let q := X-c
  let z := A * Real.sqrt (-w*c)
  let p₁ := ((q,z),A^2-z^2/q)
  let p₂ := ((q,0),X)
  CenterSwap n hα ξ τ η A μ p₁ p₂ ∧ CenterSwap n hα ξ τ η A μ p₂ p₁

def BoxEstimates (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ τ : ℝ) : Prop :=
  ∀ μ A, Vanishing n hα ξ τ μ A → ∃ η b : ℝ, 0 < η ∧ 0 < b ∧
    ∀ᶠ j in atTop, ∀ w ∈ Icc (-b) 0, Boxes n hα ξ τ η (A j) (μ j) w

/-- The actual D_A in `eq:compare`, specialized to a critical-value
branch expressed directly in w. -/
def continued (n : ℕ) (A : ℝ) (μ : FinitePrior Alt) (F : ℂ → ℂ) (w : ℂ) :=
  Tavg (0 : Fin (n+2)) A μ w (F w) (Complex.sqrt (w*F w))

private theorem root_sq (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem root_bound {w z : ℂ} {K : ℝ} (hK : 1 ≤ K) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ K) :
    ‖Complex.sqrt (w*z)‖ ≤ K := by
  have h : ‖Complex.sqrt (w*z)‖^2 ≤ K := by
    rw [← norm_pow,root_sq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hz
  nlinarith


variable {n : ℕ} {α ξ τ b K η a : ℝ} {F : ℂ → ℂ} {μ : FinitePrior Alt}

theorem Window.agrees (h : Window n α a b K F) (μ : FinitePrior Alt) {w : ℝ}
    (hw : |w| ≤ b) {z : ℂ} (hz : z^2 = w * (axisCut n α (a^2*(1-w)):ℂ)) :
    continued n a μ F w =
      Tavg (0 : Fin (n+2)) a μ w (axisCut n α (a^2*(1-w))) z := by
  rw [continued,h.real w hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_sq _).trans hz.symm) with he|he
  · rw [he]
  · rw [he,Tavg_neg]

/-- Uniform feasibility of the two centers on the entire negative ray
for large A. The comparison proper is only invoked near w = 0. -/
theorem centers_feasible (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ A : ℝ in atTop, ∀ w : ℝ, w ≤ 0 →
      let X := A^2*(1-w)
      let c := axisCut n α X
      0 < c ∧ (A * Real.sqrt (-w*c))^2 < (X-c)*c := by
  obtain ⟨c₀,⟨h₀,he⟩,_⟩ := Calibration.exists_unique_marginal (chiCalibration n) hα
  have h := (axisCut_eventually n hα).and
    ((axisCut_limit n hα h₀ he).eventually (gt_mem_nhds (lt_add_one c₀)))
  have ht := tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  filter_upwards [ht.eventually (eventually_ge_atTop L),
    ht.eventually (eventually_gt_atTop (c₀+1))] with A hA hA'
  intro w hw
  let X := A^2*(1-w)
  let c := axisCut n α X
  have hx : L ≤ X := hA.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have hc : 0 < c := (hL _ hx).1.1
  have hlt : c < A^2 := (hL _ hx).2.trans hA'
  refine ⟨hc,?_⟩
  change (A * Real.sqrt (-w*c))^2 < (X-c)*c
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (neg_nonneg.mpr hw) hc.le)]
  unfold X
  linarith only [mul_lt_mul_of_pos_right hlt hc]

end CLRT.Scale
