module

public import CLRT.SwitchCalibration
public import CLRT.AnnulusCriticalOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The critical quadratic coefficient on the boundary in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

variable {q c t : ℝ} {n : ℕ} {α : ℝ}

def multiplier₀ (q c : ℝ) := q*(1-c/(q+c)*(q+1))
def multiplier₁ (q c : ℝ) := 1-2*q*(c/(q+c))
def multiplier₂ (q c : ℝ) := -(c/(q+c))

def quadraticCoeff (H : ℝ → ℝ) (t c : ℝ) :=
  t^2*(H t + deriv H t/t -
    c/(t^2+c)*((t^2+1)*H t + 2*t*deriv H t + deriv (deriv H) t))

theorem quadraticCoeff_group (H : ℝ → ℝ) (ht : 0 < t) (c : ℝ) :
    quadraticCoeff H t c = multiplier₀ (t^2) c * H t +
      multiplier₁ (t^2) c * (t * deriv H t) + multiplier₂ (t^2) c * (t^2 * deriv (deriv H) t) := by
  unfold quadraticCoeff multiplier₀ multiplier₁ multiplier₂
  have he : t^2 * (deriv H t/t) = t * deriv H t := by field_simp
  linear_combination he


theorem multiplier₀_identity (ht : 0 < t) (hc : 0 < c) :
    multiplier₀ (t^2) c = t^4*(1-c)/(t^2+c) := by
  unfold multiplier₀
  field_simp
  ring

theorem multiplier_formulas (hq : 0 < q) (hc : 0 < c) :
    multiplier₀ q c = -(q*(c-1)) * (1 + c * (1/q))⁻¹ ∧
    multiplier₁ q c = 1 + (-2)*c * (1 + c * (1/q))⁻¹ ∧
    multiplier₂ q c = (-1)*(1/q)*c * (1 + c * (1/q))⁻¹ := by
  unfold multiplier₀ multiplier₁ multiplier₂
  constructor
  · field_simp; ring
  constructor <;> field_simp
  ring


/-- The three leading multipliers in `sec:rapid` at the critical size. -/
theorem multiplier_limits (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1) :
    Tendsto (fun q => multiplier₀ q (knownCritical n α q)) atTop (𝓝 (-((n:ℝ)+1))) ∧
    Tendsto (fun q => multiplier₁ q (knownCritical n α q)) atTop (𝓝 (-1)) ∧
    Tendsto (fun q => multiplier₂ q (knownCritical n α q)) atTop (𝓝 0) := by
  have hc : Tendsto (knownCritical n α) atTop (𝓝 1) := by
    have h : Tendsto (knownCritical n α) atTop (𝓝 (zStar hα ^2)) := FirstOrder.cutoff_limit (n+1) hα
    simpa [hz] using h
  have hh := Switch.cutoff_expansion n hα
  rw [hz,one_pow,one_mul] at hh
  have hq : Tendsto (fun q : ℝ => 1/q) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  have hi : Tendsto (fun q => (1 + knownCritical n α q * (1/q))⁻¹) atTop (𝓝 1) := by
    simpa using ((hc.mul hq).const_add 1).inv₀ (by norm_num)
  have he := fun q (h : 0 < q) =>
    multiplier_formulas h (show 0 < knownCritical n α q from FirstOrder.cutoff_positive (n+1) hα q)
  constructor
  · have hp := hh.neg.mul hi
    rw [mul_one] at hp
    exact hp.congr' ((eventually_gt_atTop 0).mono fun q h => (he q h).1.symm)
  constructor
  · have hp := (((hc.const_mul (-2)).mul hi).const_add 1)
    rw [show (1:ℝ)+ -2*1*1 = -1 by norm_num] at hp
    exact hp.congr' ((eventually_gt_atTop 0).mono fun q h => (he q h).2.1.symm)
  · have hp := ((hq.const_mul (-1)).mul hc).mul hi
    simp only [mul_zero,zero_mul] at hp
    exact hp.congr' ((eventually_gt_atTop 0).mono fun q h => (he q h).2.2.symm)


theorem quadraticCoeff_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1)
    (H : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (hx : 0 < x)
    (h₀ : Tendsto (fun B => H B (B*x)) atTop (𝓝 (P x)))
    (h₁ : Tendsto (fun B => B*deriv (H B) (B*x)) atTop (𝓝 (deriv P x)))
    (h₂ : Tendsto (fun B => B^2*deriv (deriv (H B)) (B*x)) atTop (𝓝 (deriv (deriv P) x))) :
    Tendsto (fun B => quadraticCoeff (H B) (B*x) (knownCritical n α ((B*x)^2))) atTop
      (𝓝 (L (n+1) P x)) := by
  obtain ⟨hA,hB,hC⟩ := multiplier_limits n hα hz
  have ht : Tendsto (fun B => (B*x)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_id.atTop_mul_const hx)
  have hh := (((hA.comp ht).mul h₀).add ((hB.comp ht).mul (h₁.const_mul x))).add
    ((hC.comp ht).mul (h₂.const_mul (x^2)))
  rw [zero_mul,add_zero,neg_one_mul,← sub_eq_add_neg,← Nat.cast_one (R := ℝ),← Nat.cast_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [quadraticCoeff_group _ (mul_pos hb hx)]
  simp only [Function.comp_apply]
  ring

end CLRT.Annulus

