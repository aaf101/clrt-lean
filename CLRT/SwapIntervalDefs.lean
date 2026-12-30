module

public import CLRT.SwitchDefs
import Mathlib.Tactic.Linarith

/-!
# Adjacent intervals on the conditional null probability scale

For the lower disagreement bound in Appendix `sec:logproof`, Y is the
squared projection cutoff and d is the width of each interval on the
probability scale. The two intervals use the same endpoint convention
as the CLRT, which accepts at equality.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Swap
open Switch (F)

/-- Appendix `sec:logproof`. Add rejection immediately below the cutoff. -/
def leftStrip (Y d : ℝ) := F ⁻¹' Ioc (F Y - d) (F Y)

/-- Appendix `sec:logproof`. Remove rejection immediately above the cutoff. -/
def rightStrip (Y d : ℝ) := F ⁻¹' Ioc (F Y) (F Y + d)

/-- Appendix `sec:logproof`. Signed change of the rejection probability. -/
def delta (Y d y : ℝ) : ℝ :=
  (leftStrip Y d).indicator 1 y - (rightStrip Y d).indicator 1 y

theorem left_measurable (Y d : ℝ) : MeasurableSet (leftStrip Y d) :=
  (chiCalibration 0).continuous.measurable measurableSet_Ioc

theorem right_measurable (Y d : ℝ) : MeasurableSet (rightStrip Y d) :=
  (chiCalibration 0).continuous.measurable measurableSet_Ioc

theorem delta_measurable : Measurable (fun p : ℝ × ℝ × ℝ => delta p.1 p.2.1 p.2.2) := by
  have hf : Measurable F := (chiCalibration 0).continuous.measurable
  let Y := fun p : ℝ × ℝ × ℝ => F p.1
  let d := fun p : ℝ × ℝ × ℝ => p.2.1
  let y := fun p : ℝ × ℝ × ℝ => F p.2.2
  have hY : Measurable Y := hf.comp measurable_fst
  have hd : Measurable d := measurable_fst.comp measurable_snd
  have hy : Measurable y := hf.comp (measurable_snd.comp measurable_snd)
  have h₁ := (measurableSet_lt (hY.sub hd) hy).inter (measurableSet_le hy hY)
  have h₂ := (measurableSet_lt hY hy).inter (measurableSet_le hy (hY.add hd))
  exact (measurable_one.indicator h₁).sub (measurable_one.indicator h₂)

theorem delta_measurable_apply {Ω : Type*} [MeasurableSpace Ω] {Y d y : Ω → ℝ}
    (hY : Measurable Y) (hd : Measurable d) (hy : Measurable y) :
    Measurable (fun ω => delta (Y ω) (d ω) (y ω)) := by
  have h := delta_measurable.comp (hY.prodMk (hd.prodMk hy))
  exact h

theorem delta_abs (Y d y : ℝ) : |delta Y d y| ≤ 1 := by
  by_cases h₁ : y ∈ leftStrip Y d <;> by_cases h₂ : y ∈ rightStrip Y d <;>
    simp [delta,h₁,h₂]

theorem strips_disjoint (Y d : ℝ) : Disjoint (leftStrip Y d) (rightStrip Y d) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2

/-- Appendix `sec:logproof`. The exchange preserves binary decisions
pointwise, including at the endpoints. -/
theorem flip_binary {Y : ℝ} (hY : 0 < Y) (d y : ℝ) :
    let r := (if Y < y then (1:ℝ) else 0) + delta Y d y
    r = 0 ∨ r = 1 := by
  intro r
  by_cases h₁ : y ∈ leftStrip Y d
  · have hx : ¬ Y < y := fun h =>
      ((chiCalibration 0).strict hY.le (hY.trans h).le h).not_ge h₁.2
    have h₂ := Set.disjoint_left.mp (strips_disjoint Y d) h₁
    simp [r,delta,h₁,h₂,hx]
  by_cases h₂ : y ∈ rightStrip Y d
  · have hx : Y < y := lt_of_not_ge fun h =>
      h₂.1.not_ge (measureReal_mono (Iic_subset_Iic.mpr h))
    simp [r,delta,h₁,h₂,hx]
  by_cases hx : Y < y <;> simp [r,delta,h₁,h₂,hx]

/-- Appendix `sec:logproof`. Uniform control of the exchanged intervals.
The same Lipschitz constant K applies to all cutoffs in [c,C]. -/
structure Strips (c C K Y d : ℝ) : Prop where
  pos : 0 < K
  nonneg : 0 ≤ d
  cutoff : Y ∈ Icc c C
  left_mass : (chiSqLaw 1).real (leftStrip Y d) = d
  right_mass : (chiSqLaw 1).real (rightStrip Y d) = d
  localization : ∀ {y : ℝ}, y ∈ leftStrip Y d ∪ rightStrip Y d →
    y ∈ Icc (c/2) (2*C) ∧ |y-Y| ≤ K*d

theorem Strips.support {c C K Y d y : ℝ} (h : Strips c C K Y d) (hy : delta Y d y ≠ 0) :
    y ∈ Icc (c/2) (2*C) ∧ |y-Y| ≤ K*d := by
  apply h.localization
  by_contra hh
  have hn := not_or.mp hh
  exact hy (by simp [delta,hn.1,hn.2])

end CLRT.Swap
