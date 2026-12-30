module

public import CLRT.KummerGrowthEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Large-index solutions of the Kummer differential equation in `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Filter
namespace CLRT.Kummer

private theorem potential_bound {S T : ℝ} {s z : ℂ} (hs : ‖s‖ ≤ S) (hz : ‖z‖ ≤ T) :
    ‖4*s - 1 + z^2‖ ≤ 4*S + 1 + T^2 := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,Complex.norm_ofNat,norm_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num)) _
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _

private theorem root_large (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C < Real.sqrt m :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop C)

/-- `eq:Kummerbound`. The difference from the free solution is uniformly of
order m^(-1/2) relative to the growing exponential, for all bounded complex s
and all bounded t in the closed right half-plane. -/
theorem growth (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (s t : ℂ) (V : ℂ → ℂ),
      ‖s‖ ≤ S → ‖t‖ ≤ T → 0 ≤ t.re →
      Differentiable ℂ V → Differentiable ℂ (deriv V) →
      V 0 = 1 → deriv V 0 = 0 →
      (∀ z : ℂ, deriv (deriv V) z = (4 * m + 4 * s - 1 + z ^ 2) * V z) →
      ‖V t - Complex.cosh (2 * Real.sqrt m * t)‖ ≤
        C / Real.sqrt m * Real.exp (2 * Real.sqrt m * t.re) := by
  let D := 4*S + 1 + T^2
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D*T + 1,by positivity,?_⟩
  filter_upwards [root_large (D*T)] with m hm
  intro s t V hs ht hr hV hD h₀ h₁ he
  let b := 2 * Real.sqrt m
  have hm₀ : 0 < Real.sqrt m := lt_of_le_of_lt (by positivity) hm
  have hb : 0 < b := by unfold b; positivity
  have hsq : (b:ℂ)^2 = 4 * (m:ℂ) := by
    have heq : b^2 = 4 * (m:ℝ) := by
      rw [show b = 2 * Real.sqrt m from rfl, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact_mod_cast heq
  let A := fun z : ℂ => 4*s - 1 + z^2
  have ha (z : ℂ) : deriv (deriv V) z = ((b:ℂ)^2 + A z) * V z := by
    rw [he,hsq]
    unfold A
    ring
  have hb' : 2*D*T ≤ b := by unfold b; linarith only [hm]
  have hp := perturbation hV hD h₀ h₁ (by unfold A; fun_prop : Continuous A) ha hb hd hT hb'
    (fun _ hz _ => potential_bound hs hz) ht hr
  have hcast : (b:ℂ) = 2 * (Real.sqrt m:ℂ) := by simp [b]
  rw [hcast] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  unfold b
  rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm₀.le

/-- `eq:Kummerbound`. On t with real part bounded away from zero the
decaying exponential cannot cancel the growing one, uniformly in s. -/
theorem growth_bounds (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (s t : ℂ) (V : ℂ → ℂ),
      ‖s‖ ≤ S → ‖t‖ ≤ T → a ≤ t.re →
      Differentiable ℂ V → Differentiable ℂ (deriv V) →
      V 0 = 1 → deriv V 0 = 0 →
      (∀ z : ℂ, deriv (deriv V) z = (4 * m + 4 * s - 1 + z ^ 2) * V z) →
      Real.exp (2 * Real.sqrt m * t.re) / 8 ≤ ‖V t‖ ∧
      ‖V t‖ ≤ 2 * Real.exp (2 * Real.sqrt m * t.re) := by
  obtain ⟨C,hC,hg⟩ := growth S T hS hT
  filter_upwards [hg,root_large (8*C),root_large (1/a)] with m hm hbig hpos
  intro s t V hs ht hr hV hD h₀ h₁ he
  let b := 2 * Real.sqrt m
  have hp : 0 < Real.sqrt m := (by positivity : 0 < 8*C).trans hbig
  have hb : 0 ≤ b := by unfold b; positivity
  have hr' := ha.le.trans hr
  have hz : 1 ≤ b * t.re := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hb)
    unfold b
    linarith only [(div_lt_iff₀ ha).mp hpos]
  have h := hm s t V hs ht hr' hV hD h₀ h₁ he
  rw [show 2 * (Real.sqrt m : ℂ) = (b:ℂ) by simp [b]] at h
  have hr₁ : C / Real.sqrt m ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
  have hd := h.trans (mul_le_mul_of_nonneg_right hr₁ (Real.exp_pos _).le)
  change ‖V t - Complex.cosh (b*t)‖ ≤ 1/8 * Real.exp (b*t.re) at hd
  change Real.exp (b*t.re) / 8 ≤ ‖V t‖ ∧ ‖V t‖ ≤ 2 * Real.exp (b*t.re)
  constructor
  · rw [norm_sub_rev] at hd
    linarith only [hd,cosh_lower hz,norm_sub_norm_le (Complex.cosh (b*t)) (V t)]
  · linarith only [hd,cosh_bound hb hr',norm_sub_norm_le (V t) (Complex.cosh (b*t)),
      Real.exp_pos (b*t.re)]

end CLRT.Kummer
