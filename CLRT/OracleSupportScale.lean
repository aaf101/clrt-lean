module

public import CLRT.OracleCut
public import CLRT.FirstDensityDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalization limits and explicit second-order calibration in `sec:dirproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Oracle
open Real

open ProbabilityTheory Inversion FirstOrder

variable {k n : ℕ} {α a b q : ℝ}


/-- Appendix `sec:firstproof`. Both tails of the normalized coefficient
have the same positive limit in absolute value. -/
theorem coefficient_tail (C : Coordinates) {ι : Type*} {l : Filter ι} {β : ι → ℝ}
    (hβ : Tendsto (fun i => |β i|) l atTop) :
    0 < |C.r₁| / √(C.r₁^2+C.r₃^2) ∧
      Tendsto (fun i => |(coefficient C (β i)).1|) l (𝓝 (|C.r₁| / √(C.r₁^2+C.r₃^2))) := by
  have hr := C.hr₁
  have hp : 0 < C.r₁^2+C.r₃^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
  refine ⟨div_pos (abs_pos.mpr hr) (sqrt_pos.mpr hp),?_⟩
  let x := fun i => β i - C.β₀
  have hx : Tendsto (fun i => |x i|) l atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [hβ.eventually (eventually_ge_atTop (A+|C.β₀|))] with i hi
    exact (le_sub_iff_add_le.mpr hi).trans (abs_sub_abs_le_abs_sub (β i) C.β₀)
  have hu : Tendsto (fun i => C.r₂ / x i) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,abs_div] using (tendsto_const_nhds (x:=|C.r₂|)).div_atTop hx
  have hv := ((hu.const_add C.r₃).pow 2).const_add (C.r₁^2)
  rw [add_zero] at hv
  apply ((tendsto_const_nhds (x:=|C.r₁|)).div hv.sqrt (sqrt_pos.mpr hp).ne').congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  have h := (abs_pos.mp hi)
  have he : (C.r₁*x i)^2 + (C.r₂+C.r₃*x i)^2 =
      (C.r₁^2 + (C.r₃ + C.r₂/x i)^2)*(x i)^2 := by field_simp; ring
  rw [coefficient_signal]
  change _ = |C.r₁ * x i / √((C.r₁*x i)^2 + (C.r₂+C.r₃*x i)^2)|
  rw [he,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),sqrt_mul (by positivity),
    sqrt_sq_eq_abs,mul_div_mul_right _ _ (abs_ne_zero.mpr h)]
  rfl

private theorem replace_axis {q c U B d z : ℝ} (hq : 0 < q) (hc : 0 < c) (hu : c ≤ U)
    (hB : 0 < B) (hd : 0 ≤ d) (he : |c-z-d/(q+c)| ≤ B/(q+c)^2) :
    |c-z-d/q| ≤ (B+d*U)/q^2 := by
  have h : |d/(q+c)-d/q| = d*c/(q*(q+c)) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_left hd hq
      (le_add_of_nonneg_right hc.le)))]
    field_simp; ring
  have ht := abs_sub_le (c-z) (d/(q+c)) (d/q)
  rw [h] at ht
  apply ht.trans
  rw [add_div]
  refine add_le_add (he.trans (div_le_div_of_nonneg_left hB.le (by positivity) ?_))
    (div_le_div₀ (mul_nonneg hd (hc.le.trans hu)) (mul_le_mul_of_nonneg_left hu hd)
      (by positivity) ?_)
  · gcongr; linarith
  rw [sq]; gcongr; linarith

theorem cutoff_expansion (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℝ in atTop,
      |knownCritical n α q - zStar hα^2 - ((n:ℝ)+1)*zStar hα^2/q| ≤ B/q^2 := by
  obtain ⟨B,hB,h⟩ := Scale.pole_axis n hα (sq_pos_of_pos (zStar_spec hα).1)
    (FirstOrder.zStar_cdf hα)
  obtain ⟨q₀,h₀⟩ := eventually_atTop.mp h
  have hp (q : ℝ) : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  refine ⟨B+((n:ℝ)+1)*zStar hα^2*knownCritical n α 0,by have := hp 0; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop q₀] with q hq hq₀
  have he := (h₀ (q+knownCritical n α q)
    (hq₀.trans (le_add_of_nonneg_right (hp q).le))).2
  rw [axisCut_on_curve n hα hq.le] at he
  exact replace_axis hq (hp q) (FirstOrder.cutoff_upper (n+1) hα q) hB (by positivity) he

end CLRT.Oracle
