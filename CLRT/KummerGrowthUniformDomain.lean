module

public import CLRT.KummerGrowthCoeff
public import CLRT.KummerReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common complex domains for the finite initial indices in `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

/-- `eq:Kummerbound`. The constant term bounds the entire real series from
below, also at the zero first parameter. -/
theorem one_le_real_M {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) : 1 ≤ (M s x).re := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,zero_first]
  · have hb := le_hasSum (real_series s x) 0
      (fun j _ => mul_nonneg (coeff_pos h j).le (pow_nonneg hx _))
    simpa [coeff_zero] using hb

/-- `eq:Kummerbound`. Use only finitely many nonvanishing conditions. -/
def growthDomain (S a : ℝ) (N : ℕ) : Set (ℂ × ℂ × ℂ) :=
  {p | ‖p.1‖ < S ∧ ‖p.2.1‖ < S ∧ ‖p.2.2‖ < S ∧ a < (p.2.1*p.2.2/2).re ∧
    ∀ m ∈ Ico 1 N, 1/2 < ‖M (p.1+m) (p.2.1*p.2.2/2)‖}

theorem growthDomain_open (S a : ℝ) (N : ℕ) : IsOpen (growthDomain S a N) := by
  have hm (m : ℕ) : Continuous (fun p : ℂ × ℂ × ℂ => M (p.1+m) (p.2.1*p.2.2/2)) :=
    continuous_M.comp (show Continuous (fun p : ℂ × ℂ × ℂ =>
      (p.1+m,p.2.1*p.2.2/2)) by fun_prop)
  let U := fun m : ℕ => {p : ℂ × ℂ × ℂ | 1/2 < ‖M (p.1+m) (p.2.1*p.2.2/2)‖}
  have hu : IsOpen (⋂ m ∈ Finset.Ico 1 N, U m) := isOpen_biInter_finset
    (fun m _ => isOpen_lt continuous_const (hm m).norm)
  have he : {p : ℂ × ℂ × ℂ | ∀ m ∈ Ico 1 N, 1/2 < ‖M (p.1+m) (p.2.1*p.2.2/2)‖} =
      ⋂ m ∈ Finset.Ico 1 N, U m := by ext; simp [U]
  unfold growthDomain
  simp only [ofPred_and,he]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter hu)))

theorem growthDomain_real {S a s l c : ℝ} (N : ℕ)
    (hs : -1 ≤ s) (hl : 0 ≤ l) (hc : 0 ≤ c) (h₁ : |s| < S)
    (h₂ : l < S) (h₃ : c < S) (h₄ : a < l*c/2) :
    ((s:ℂ),(l:ℂ),(c:ℂ)) ∈ growthDomain S a N := by
  refine ⟨by simpa using h₁,by simpa [abs_of_nonneg hl] using h₂,
    by simpa [abs_of_nonneg hc] using h₃,by simpa using h₄,?_⟩
  intro m hm
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm.1
  have hx := one_le_real_M (show 0 ≤ s+m by linarith only [hs,hm₁])
    (show 0 ≤ l*c/2 by positivity)
  push_cast at hx
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) (hx.trans (Complex.re_le_norm _))

end CLRT.Kummer
