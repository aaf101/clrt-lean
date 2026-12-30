module

public import CLRT.KummerBranch
public import CLRT.KummerWronskian

/-!
# The angular parameter as a function of scale

The implicit branch and its real-root conditions are combined here.
-/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Kummer

/-- `sec:logproof` before `lem:angular`. Existence on a single open
neighborhood of all mixture scales, including both endpoints. -/
theorem angular_parameter {c : ℝ} (hc : 1 < c) (Λ : ℝ) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ Complex.ofReal '' Icc (1:ℝ) Λ ⊆ U ∧
      AnalyticOnNhd ℂ f U ∧
      (∀ z ∈ U, (f z).re ∈ Ioo (-1:ℝ) 0 ∧ M (f z) (z*c/2) = 0 ∧ ‖f z + 1/2‖ < 1) ∧
      ∀ t : ℝ, (t:ℂ) ∈ U → (f t).im = 0 :=
  zero_branch unique_root simple_root hc Λ

/-- At a positive decrease in scale, the zeroth diagonal entry in
`eq:volterra` is strictly positive for real parameters. -/
theorem lower_scale {s L c η : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0)
    (hc : 0 < c) (hη : 0 < η) (hL : η ≤ L) (h : M s ↑(L*c/2) = 0) :
    0 < (M s ↑((L-η)*c/2)).re := by
  have hlo : 0 ≤ (L-η)*c/2 := by have := sub_nonneg.mpr hL; positivity
  have hhi : (L-η)*c/2 < L*c/2 := by nlinarith
  have he := decreasing_M hs (mem_Ici.mpr hlo) (mem_Ici.mpr (hlo.trans hhi.le)) hhi
  simpa only [h,Complex.zero_re] using he

end CLRT.Kummer
