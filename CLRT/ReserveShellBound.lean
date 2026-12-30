module

public import CLRT.ReserveShellMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Lower bounds on a shell and its complement in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Reserve.Shell
open Conditional Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b c l L M η z : ℝ}

def factor (c l : ℝ) := c / ((l+3)^2*(l+4))

theorem factor_pos (hc : 0 < c) (hl : 0 ≤ l) : 0 < factor c l := by
  unfold factor
  positivity

def shape (a b z : ℝ) := a^2 * Real.cosh (a*z) / (1+b)^4

theorem shape_pos (ha : 0 < a) (hb : 0 ≤ b) (z : ℝ) : 0 < shape a b z := by
  have := Real.cosh_pos (a*z)
  unfold shape
  positivity

private theorem shell_scale (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hl : 0 ≤ l)
    (z : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ b+l+3) :
    factor c l * shape a b z ≤ c*a^2*Real.cosh (a*z)/(t^2*(1+b*t)) := by
  have h₁ : t ≤ (l+3)*(1+b) := by nlinarith
  have h₂ : 1+b*t ≤ (l+4)*(1+b)^2 := by
    calc
      _ ≤ 1+b*(b+l+3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hl (sq_nonneg b)]
  have hh := mul_le_mul (pow_le_pow_left₀ ht.le h₁ 2) h₂ (by positivity) (by positivity)
  have hm := Real.cosh_pos (a*z)
  unfold factor shape
  rw [div_mul_div_comm, mul_assoc c (a^2) _ |>.symm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact hh.trans_eq (by ring)

/-- For b below the chosen threshold the penalty E can be set to zero. -/
theorem integrated (hu : colSq u = 1) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hl : 0 ≤ l) (hl' : L ≤ b+l) (hL : 0 < L) {E : ℝ} (hE : 0 ≤ E)
    {f : ℝ → ℝ} (hi : Integrable (fun T => f (Real.sqrt (colSq T))) (gaussian (b • u)))
    (h₁ : ∀ t, t < L → f t = 0)
    (h₂ : ∀ t ≥ L, (1-η)*b ≤ t → 0 < f t)
    (h₃ : ∀ t ≥ L, b ≤ t → c*a^2*Real.cosh (a*z)/(t^2*(1+b*t)) ≤ f t)
    (h₄ : ∀ t ≥ L, t < (1-η)*b → -E ≤ f t) :
    mass n l * (factor c l * shape a b z) - (gaussian (b • u)).real (low n b η) * E ≤
      ∫ T, f (Real.sqrt (colSq T)) ∂gaussian (b • u) := by
  let A := factor c l * shape a b z
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (mass_le hu hb hl)
    (mul_pos (factor_pos hc hl) (shape_pos ha hb z)).le) le_rfl) ?_
  rw [← smul_eq_mul _ A,← smul_eq_mul _ E,← integral_indicator_const A (region_measurable n b l),
    ← integral_indicator_const E (low_measurable n b η)]
  have hr := (integrable_const (μ := gaussian (b • u)) A).indicator (region_measurable n b l)
  have ht := (integrable_const (μ := gaussian (b • u)) E).indicator (low_measurable n b η)
  rw [← integral_sub hr ht]
  refine integral_mono (hr.sub ht) hi fun T => ?_
  dsimp only
  by_cases h : T ∈ region n b l
  · rw [indicator_of_mem h]
    change Real.sqrt (colSq T) ∈ Icc (b+l) (b+l+3) at h
    have hm := hl'.trans h.1
    exact (sub_le_self _ (indicator_nonneg (fun _ _ => hE) _)).trans
      ((shell_scale ha hb hc hl z (hL.trans_le hm) h.2).trans
        (h₃ _ hm ((le_add_of_nonneg_right hl).trans h.1)))
  rw [indicator_of_notMem h,zero_sub]
  rcases lt_or_ge (Real.sqrt (colSq T)) L with hh|hh
  · rw [h₁ _ hh]
    exact neg_nonpos.mpr (indicator_nonneg (fun _ _ => hE) _)
  by_cases hs : T ∈ low n b η
  · rw [indicator_of_mem hs]
    exact h₄ _ hh hs
  rw [indicator_of_notMem hs,neg_zero]
  exact (h₂ _ hh (le_of_not_gt hs)).le

/-- Strict positivity outside the cone only requires a strict gain
above the truncation point and zero change elsewhere. -/
theorem outside (hu : colSq u = 1) (hb : 0 ≤ b) (hL : 0 < L)
    {f : ℝ → ℝ} (hi : Integrable (fun T => f (Real.sqrt (colSq T))) (gaussian (b • u)))
    (h₁ : ∀ t, t < L → f t = 0) (h₂ : ∀ t ≥ L, 0 < f t) :
    0 < ∫ T, f (Real.sqrt (colSq T)) ∂gaussian (b • u) := by
  have hn (t) : 0 ≤ f t := by
    rcases lt_or_ge t L with h|h
    · exact (h₁ t h).ge
    · exact (h₂ t h).le
  apply (integral_pos_iff_support_of_nonneg (fun T => hn (Real.sqrt (colSq T))) hi).mpr
  have hp := (mass_pos n L).trans_le (mass_le hu hb hL.le)
  refine lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hp).1 (measure_mono ?_)
  intro T hT
  change Real.sqrt (colSq T) ∈ Icc (b+L) (b+L+3) at hT
  exact (h₂ _ ((le_add_of_nonneg_left hb).trans hT.1)).ne'

end CLRT.Reserve.Shell
