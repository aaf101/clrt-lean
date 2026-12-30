module

public import CLRT.LocalCube
import all CLRT.UpperRatioMoment

/-! The two angular ranges in Appendix J.6. -/

@[expose] public section
noncomputable section
open Set Filter
namespace CLRT.Upper
open Rates

/-- `sec:logproof`. Combine the optimized Taylor bound with the
large-angle estimate before normalizing by the squared shift. -/
theorem cube_sup (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, G C n hα R ≤ Real.exp (-(1/4-ε)*R^2) := by
  intro ε hε
  obtain ⟨d,hd,hd'⟩ := exists_between (show max (1/4-ε) 0 < 1/4 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between (show 2*d < 1/2 by linarith)
  have hd₀ := (max_lt_iff.mp hd).2
  have hv₀ : 0 < v := by linarith
  filter_upwards [cube_rate C n hα ha ⟨hv₀,hv'⟩ ⟨hd₀,hd'⟩,
    large_tail (n+2) (1+2*Real.sqrt (knownCritical n α 0)) (show d < v/2 by linarith),
    eventually_ge_atTop (2:ℝ)] with R hsmall hlarge hR
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  refine le_trans (b := Real.exp (-d * R^2)) ?_
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      (max_lt_iff.mp hd).1.le) (sq_nonneg _)))
  rcases le_total (a^2) (v*R^2) with h|h
  · exact hsmall ψ hw a b he h u hu
  · exact (large_angle n hα ψ u hu hR he ⟨hv₀.le,hv'.le⟩ h).trans hlarge

end CLRT.Upper
