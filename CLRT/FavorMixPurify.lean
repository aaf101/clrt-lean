module

public import CLRT.FavorMixPositive
public import CLRT.PolarReorder
public import CLRT.FavorOuterAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing randomization from the directional test in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n : ℕ} {α K : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ρ : Test (Columns (n+2))}

/-- `thm:rates` (ii). A single nonrandomized test works for both
signs of both means. The direction is fixed before observing the data. -/
structure DirectionalWitness (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (τ : Test (Columns (n+2))) : Prop where
  binary : τ.Binary
  similar : CondSimilar α τ
  evenS : ∀ S T, τ.reject (-S,T) = τ.reject (S,T)
  evenT : ∀ S T, τ.reject (S,-T) = τ.reject (S,T)
  strict : ∀ a b : ℝ, a ≠ 0 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
    0 < gain (columnsLaw (a • u) (b • u)) τ (clrtLevel n hα).1
  preferred : ∀ a : ℝ, a ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in comap (fun b : ℝ => |b|) atTop,
    c * axisRate n |b| / b^2 ≤
      gain (columnsLaw (a • axis n) (b • axis n)) τ (clrtLevel n hα).1

private theorem preferred_abs (h : Directional n hα ρ K) {a : ℝ} (ha : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in comap (fun b : ℝ => |b|) atTop,
      c * axisRate n |b| / b^2 ≤
        gain (columnsLaw (a • axis n) (b • axis n)) ρ (clrtLevel n hα).1 := by
  obtain ⟨c,hc,hg⟩ := h.preferred |a| (abs_pos.mpr ha)
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun b : ℝ => |b|) (comap (fun b : ℝ => |b|) atTop) atTop := tendsto_comap
  filter_upwards [ht.eventually hg] with b hb
  change c * axisRate n |b| / |b|^2 ≤ _ at hb
  have hφ : (∫ p, (clrtLevel n hα).1.reject p ∂columnsLaw (|a| • axis n) (|b| • axis n)) =
      ∫ p, (clrtLevel n hα).1.reject p ∂columnsLaw (a • axis n) (b • axis n) :=
    meanPower_abs (knownRule n hα) a b (Outer.axis_unit n)
  simpa only [sq_abs,gain,even_power ρ h.evenS h.evenT (axis n) a b,hφ] using hb


/-- `sec:angular`. The same ordered rule preserves the strict power
gains and preferred-direction rates of the fixed mixture. -/
theorem Directional.witness (ht : alphaZero < α) (h : Directional n hα ρ K) :
    ∃ τ, DirectionalWitness n hα τ := by
  obtain ⟨ψ,χ,ζ,hψ,hχ,hζ,hg⟩ := reserves ht h
  let μ := trio (asTest ψ (n+2)) (asTest χ (n+2)) ρ hζ
  have hs : CondSimilar α μ := trio_similar hψ hχ h.similar hζ
  have hx (S T : Fin (n+2) → ℝ) : μ.reject (-S,T) = μ.reject (S,T) := by
    simp only [μ,trio,(separate_signs ψ S T).1,(separate_signs χ S T).1,h.evenS]
  have hy (S T : Fin (n+2) → ℝ) : μ.reject (S,-T) = μ.reject (S,T) := by
    simp only [μ,trio,(separate_signs ψ S T).2,(separate_signs χ S T).2,h.evenT]
  have hpower (m v : Fin (n+2) → ℝ) : gain (columnsLaw m v) μ (clrtLevel n hα).1 ≤
      gain (columnsLaw m v) (Polar.ordered μ) (clrtLevel n hα).1 :=
    sub_le_sub (Polar.ordered_power μ hx m v) le_rfl
  refine ⟨Polar.ordered μ,Polar.ordered_binary _,Polar.ordered_similar hs,
    Polar.ordered_evenS μ hx,Polar.ordered_evenT μ hy,?_,?_⟩
  · intro a b ha u hu
    refine lt_of_lt_of_le ?_ (hpower _ _)
    unfold μ
    rw [trio_gain]
    exact div_pos (hg _ _ ha u hu).2 (by positivity)
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := preferred_abs h ha
    refine ⟨ζ*c/(2+ζ),by positivity,?_⟩
    filter_upwards [hc'] with b hb
    refine le_trans ?_ (hpower _ _)
    unfold μ
    rw [trio_gain,show ζ*c/(2+ζ) * axisRate n |b| / b^2 =
        ζ*(c*axisRate n |b|/b^2)/(2+ζ) by ring]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_of_le
      (hg _ _ ha _ (Outer.axis_unit n)).1.le (mul_le_mul_of_nonneg_left hb hζ.le))
      (by positivity)

end CLRT.Favor
