module

public import CLRT.Decision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace CLRT

/-- `eq:experiment`. Signed strength w represents the magnitude and the
orientation together in dimension one. In higher dimensions, a negative w
reverses the common direction. -/
structure Coordinates where
  β₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  hr₁ : r₁ ≠ 0
  hr₂ : r₂ ≠ 0

namespace Coordinates
variable (C : Coordinates)

def a (β w : ℝ) : ℝ := w * C.r₁ * (β - C.β₀)
def b (β w : ℝ) : ℝ := w * (C.r₂ + C.r₃ * (β - C.β₀))
def slope : ℝ := C.r₃ / C.r₁

/-- `eq:experiment`. Identification in the reduced experiment. -/
theorem identified_iff (β w : ℝ) :
    C.a β w ≠ 0 ↔ w ≠ 0 ∧ β ≠ C.β₀ := by
  simp [a, C.hr₁, sub_eq_zero, not_or]

/-- `eq:experiment`. The omitted line has zero signed strength. -/
theorem recover_strength (β w : ℝ) :
    C.b β w - C.slope * C.a β w = w * C.r₂ := by
  unfold a b slope
  field_simp [C.hr₁]
  ring

/-- `eq:experiment`. Every null mean of T is attainable. -/
theorem null_means (y : ℝ) :
    C.a C.β₀ (y / C.r₂) = 0 ∧ C.b C.β₀ (y / C.r₂) = y := by
  simp [a, b, C.hr₂]

/-- Section 2.1, following `eq:experiment`. For nonzero first coordinate
the excluded line is the only restriction. Both scalar means are matched. -/
theorem attainable_iff {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (∃ β w, β ≠ C.β₀ ∧ C.a β w = x ∧ C.b β w = y) ↔ y ≠ C.slope * x := by
  constructor
  · rintro ⟨β, w, _, rfl, rfl⟩
    have hw := ((C.identified_iff β w).mp hx).1
    apply sub_ne_zero.mp
    rw [C.recover_strength]
    exact mul_ne_zero hw C.hr₂
  · intro h
    let w := (y - C.slope * x) / C.r₂
    have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) C.hr₂
    let β := C.β₀ + x / (w * C.r₁)
    have hA : C.a β w = x := by
      unfold a β
      rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_ne_zero hw C.hr₁)]
    have hB := C.recover_strength β w
    have hwr : w * C.r₂ = y - C.slope * x := div_mul_cancel₀ _ C.hr₂
    rw [hA, hwr] at hB
    exact ⟨β, w, ((C.identified_iff β w).mp (by rw [hA]; exact hx)).2, hA,
      by linarith only [hB]⟩

/-- Section 2.1, following `eq:experiment`. Identified means uniquely
determine the structural coefficient and the signed first stage. -/
theorem identified_unique {β β' w w' : ℝ}
    (hx : C.a β w ≠ 0) (ha : C.a β w = C.a β' w') (hb : C.b β w = C.b β' w') :
    β = β' ∧ w = w' := by
  have h := C.recover_strength β w
  rw [ha, hb, C.recover_strength] at h
  have hw : w = w' := mul_right_cancel₀ C.hr₂ h.symm
  subst w'
  have hn := mul_ne_zero ((C.identified_iff β w).mp hx).1 C.hr₁
  unfold a at ha
  have hβ := mul_left_cancel₀ hn ha
  exact ⟨by linarith only [hβ], rfl⟩

/-- Section 2.1. Continuity extends weak inequalities to the omitted line. -/
theorem extend_to_line (f g : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ≠ 0)
    (hf : Continuous (f x)) (hg : Continuous (g x))
    (h : ∀ β w, β ≠ C.β₀ → C.a β w = x → f x (C.b β w) ≤ g x (C.b β w)) :
    ∀ y, f x y ≤ g x y := by
  have off : ∀ y, y ≠ C.slope * x → f x y ≤ g x y := by
    intro y hy
    obtain ⟨β, w, hβ, ha, rfl⟩ := (C.attainable_iff hx y).mpr hy
    exact h β w hβ ha
  intro y
  by_cases hy : y = C.slope * x
  · subst y
    exact le_of_tendsto_of_tendsto
      (hf.continuousWithinAt (s := {C.slope * x}ᶜ))
      (hg.continuousWithinAt (s := {C.slope * x}ᶜ))
      (eventually_mem_nhdsWithin.mono fun y h' => off y h')
  · exact off y hy

end Coordinates
end CLRT
