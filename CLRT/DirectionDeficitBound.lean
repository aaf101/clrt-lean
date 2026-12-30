module

public import CLRT.DirectionDeficitLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.DirectionUpper
open Oracle Conditional FirstOrder

variable {n k : ℕ} {u : Fin k → ℝ} {s b α z : ℝ}

/-- `eq:complex`. The absolute error against the centered paired
likelihood is bounded uniformly in the shift and the competitor. -/
theorem weighted_deficit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ψ, Rates.feasible C n hα ψ →
    ∀ (b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 → 1 ≤ |b| → ∀ s : ℝ, 0 ≤ s →
    let F := fun p => |ψ.reject p - (clrtLevel n hα).1.reject p| * Real.exp (-(s^2)/2) *
      |Real.cosh (s * colDot u p.1) - Real.cosh (s * zStar hα)|
    Integrable F (columnsLaw 0 (b • u)) ∧ (∫ p, F p ∂columnsLaw 0 (b • u)) ≤ K/b^2 := by
  obtain ⟨K,γ,hK,hγ,hg⟩ := scaled_bound n hα
  refine ⟨2*K,by positivity,?_⟩
  intro C ψ hψ b u hu hb s _ F
  let φ := (clrtLevel n hα).1
  have hb' := abs_pos.mp (zero_lt_one.trans_le hb)
  have hn := condSimilar_null (known_clrt_condSimilar n hα) (b • u)
  refine ⟨cost_int ψ φ u (b • u) (zStar hα) s,?_⟩
  rw [mul_div_assoc]
  apply cost_bound ψ φ hu (zStar_spec hα).1 s (b • u)
  · intro τ hτ
    rw [oracle_size hα u hu]
    rcases hτ with rfl|hτ
    · exact condSimilar_null (Rates.feasible_similar hψ) _
    rw [mem_singleton_iff.mp hτ]
    exact hn
  intro τ hτ a
  have he : meanPower (knownRule n hα) a b u ≤ ∫ p, τ.reject p ∂columnsLaw (a • u) (b • u) := by
    rcases hτ with rfl|hτ
    · exact (known_direction n hα C _ u hu a b hψ).1
    rw [mem_singleton_iff.mp hτ]
    exact le_rfl
  have hm : K * Real.exp (-γ*a^2) ≤ K :=
    mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _)))
  have hp : 0 < a^2+b^2 := by positivity
  have hk := (le_div_iff₀' hp).mpr ((hg a b u hu).trans hm)
  exact (show _ ≤ 1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a from
    by linarith only [he]).trans (hk.trans
      (div_le_div_of_nonneg_left hK.le (sq_pos_of_ne_zero hb') (le_add_of_nonneg_left (sq_nonneg a))))

end CLRT.DirectionUpper
