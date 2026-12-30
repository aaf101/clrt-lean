module

public import CLRT.Geometry
public import CLRT.Purification

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT

/-- `sec:dual`. Positive definiteness of the shifted Gram matrix. -/
theorem can_change_iff (x q z ξ : ℝ) :
    ξ < gramMinus x q z ↔ ξ < q ∧ z ^ 2 < (q - ξ) * (x - ξ) := by
  unfold gramMinus gramPlus
  have hsq : 0 ≤ (x - q) ^ 2 + 4 * z ^ 2 := by positivity
  constructor
  · intro h
    have hroot : Real.sqrt ((x - q) ^ 2 + 4 * z ^ 2) < x + q - 2 * ξ := by
      linarith only [h]
    have hs : (x - q) ^ 2 ≤ (x - q) ^ 2 + 4 * z ^ 2 := by
      exact le_add_of_nonneg_right (by positivity)
    have hp := (Real.sqrt_nonneg _).trans hroot.le
    exact ⟨by linarith only [hroot, Real.le_sqrt_of_sq_le hs],
      by linarith only [(Real.sqrt_lt hsq hp).mp hroot]⟩
  · rintro ⟨hq, hz⟩
    have hx := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg z) hz) (sub_pos.mpr hq).le
    have hroot : Real.sqrt ((x - q) ^ 2 + 4 * z ^ 2) < x + q - 2 * ξ :=
      (Real.sqrt_lt hsq (by linarith only [hx, hq])).mpr (by linarith only [hz])
    linarith only [hroot]

/-- Lower endpoint of I(q,z) in the proof of `thm:main`. Used only for q > ξ. -/
def endpoint (ξ q z : ℝ) := ξ + ξ * z ^ 2 / (q * (q - ξ))

/-- `sec:dual`. The set on which one may change the decision is empty for
q ≤ ξ. Above ξ it is the upper interval used by the rearrangement. -/
theorem change_interval (q z d ξ : ℝ) (hξ : 0 ≤ ξ) :
    ξ < gramMinus (d + z ^ 2 / q) q z ↔ ξ < q ∧ endpoint ξ q z < d := by
  rw [can_change_iff]
  refine and_congr_right fun hq => ?_
  have h : 0 < q - ξ := sub_pos.mpr hq
  have hp := lt_of_le_of_lt hξ hq
  have he : endpoint ξ q z = ξ + z ^ 2 / (q - ξ) - z ^ 2 / q := by
    unfold endpoint
    field_simp
    ring
  rw [he, ← div_lt_iff₀' h]
  constructor <;> intro h' <;> linarith only [h']

theorem endpoint_nonneg {ξ q : ℝ} (hξ : 0 ≤ ξ) (hq : ξ < q) (z : ℝ) :
    0 ≤ endpoint ξ q z := by
  have h := sub_pos.mpr hq
  have h' := hξ.trans hq.le
  unfold endpoint
  positivity

/-- `eq:objective`. Direction-averaged likelihood with the two signs of a. -/
def kernel (F : ℝ → ℝ) (a b x z q : ℝ) :=
  (F (a ^ 2 * x + b ^ 2 * q + 2 * a * b * z) +
   F (a ^ 2 * x + b ^ 2 * q - 2 * a * b * z)) / 2

def likelihoodDiff (F : ℝ → ℝ) (a b q z d : ℝ) :=
  (kernel F a b (d + z ^ 2 / q) z q - F (b ^ 2 * q)) / a ^ 2

private theorem argument_eq (a b z d : ℝ) {q : ℝ} (hq : 0 < q) :
    a ^ 2 * (d + z ^ 2 / q) + b ^ 2 * q + 2 * a * b * z =
      a ^ 2 * d + (a * z + b * q) ^ 2 / q := by
  field_simp
  ring

/-- `sec:dual`. Both terms of the likelihood kernel increase in residual d.
Only monotonicity of F on nonnegative arguments is needed. -/
theorem likelihoodDiff_mono {F : ℝ → ℝ} (hF : MonotoneOn F (Ici 0)) (a b z : ℝ)
    {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    MonotoneOn (likelihoodDiff F a b q z) (Ici l) := by
  intro x hx y _ hxy
  have hm (v : ℝ) :
      F (a ^ 2 * (x + z ^ 2 / q) + v ^ 2 * q + 2 * a * v * z) ≤
      F (a ^ 2 * (y + z ^ 2 / q) + v ^ 2 * q + 2 * a * v * z) := by
    rw [argument_eq a v z x hq, argument_eq a v z y hq]
    have h₁ := hl.trans (show l ≤ x from hx)
    have h₂ := h₁.trans hxy
    exact hF (show 0 ≤ _ by positivity) (show 0 ≤ _ by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left hxy (sq_nonneg a)) _)
  have hn := hm (-b)
  simp only [neg_sq, mul_neg, neg_mul, ← sub_eq_add_neg] at hn
  exact div_le_div_of_nonneg_right
    (sub_le_sub (div_le_div_of_nonneg_right (add_le_add (hm b) hn)
      (by norm_num : (0 : ℝ) ≤ 2)) le_rfl) (sq_nonneg _)

/-- Reduced data in `sec:dual`, ordered as ((q, |z|), d). -/
abbrev Data := (ℝ × ℝ) × ℝ

def coordQ (p : Data) := p.1.1

def agreement (ξ : ℝ) : Set Data :=
  {p | gramMinus (p.2 + p.1.2 ^ 2 / p.1.1) p.1.1 p.1.2 ≤ ξ}

theorem agreement_iff {ξ : ℝ} (hξ : 0 ≤ ξ) (y : ℝ × ℝ) (x : ℝ) :
    (y, x) ∈ agreement ξ ↔ ¬ (ξ < y.1 ∧ endpoint ξ y.1 y.2 < x) := by
  rw [← change_interval _ _ _ _ hξ, not_lt]
  rfl

theorem endpoint_measurable (ξ : ℝ) :
    Measurable (fun y : ℝ × ℝ => endpoint ξ y.1 y.2) := by
  unfold endpoint
  fun_prop

theorem agreement_measurable {ξ : ℝ} (hξ : 0 ≤ ξ) : MeasurableSet (agreement ξ) := by
  have h : agreement ξ = {p : Data | ξ < p.1.1 ∧ endpoint ξ p.1.1 p.1.2 < p.2}ᶜ := by
    ext ⟨y, x⟩
    exact agreement_iff hξ y x
  rw [h]
  exact ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
    (measurableSet_lt ((endpoint_measurable ξ).comp measurable_fst) measurable_snd)).compl

end CLRT
