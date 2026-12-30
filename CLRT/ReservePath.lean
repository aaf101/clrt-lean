module

public import CLRT.ReserveComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matched-strip path comparison for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

/-- Local slope control valid on good radial shells and on the large-a cone. -/
theorem slope_limit (hH : 0 < H) (hη : H < η) (hz : 0 < z) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ t ≥ L, ∀ a b y m : ℝ,
      0 < a → 0 ≤ b → z ≤ Real.sqrt y → 0 ≤ m → m*t^2 ≤ H →
      (η*b ≤ t ∨ 3*b ≤ a) →
      m + m*(b*t)/(a*Real.sqrt y)*min (a*Real.sqrt y) 1 ≤ 1-δ := by
  let δ := (1-H/η)/2
  have hη' := hH.trans hη
  have hδ : 0 < δ := half_pos (sub_pos.mpr ((div_lt_one hη').mpr hη))
  let L := max 1 (max (H/δ) (η/z))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨δ,L,hδ,hL,?_⟩
  intro t ht a b y m ha hb hy hm hu hg
  have ht' : 0 < t := hL.trans_le ht
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht
  have ht₂ : H/δ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht₃ : η/z ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hm' : m ≤ δ := by
    apply le_of_mul_le_mul_left _ ht'
    calc
      _ ≤ m*t^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show t ≤ t^2 by
                          nlinarith only [ht₁]) hm]
      _ ≤ H := hu
      _ ≤ t*δ := (div_le_iff₀ hδ).mp ht₂
  have hv : 0 < a*Real.sqrt y := mul_pos ha (hz.trans_le hy)
  have hb' : m*(b*t)/(a*Real.sqrt y)*min (a*Real.sqrt y) 1 ≤ H/η := by
    rcases hg with hg|hg
    · have hd := mul_le_mul_of_nonneg_left (min_le_left (a*Real.sqrt y) 1)
        (show 0 ≤ m*(b*t)/(a*Real.sqrt y) by positivity)
      rw [div_mul_cancel₀ _ hv.ne'] at hd
      refine hd.trans ((le_div_iff₀ hη').mpr ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hm ht'.le),hu]
    · apply le_trans (mul_le_of_le_one_right (by positivity) (min_le_right _ _))
      rw [div_le_div_iff₀ hv hη']
      have hb'' : b*η ≤ t*(a*Real.sqrt y) := by
        have him : η ≤ t*Real.sqrt y := ((div_le_iff₀ hz).mp ht₃).trans
          (mul_le_mul_of_nonneg_left hy ht'.le)
        nlinarith only [mul_le_mul_of_nonneg_right (show b ≤ a by linarith) hη'.le,
          mul_le_mul_of_nonneg_left him ha.le]
      nlinarith only [mul_le_mul_of_nonneg_left hb'' (mul_nonneg hm ht'.le),
        mul_le_mul_of_nonneg_right hu hv.le]
  unfold δ at *
  linarith


end CLRT.Reserve
