module

public import CLRT.AnnulusCriticalTaylor
public import CLRT.AnnulusHeatScore
public import CLRT.PoleCalibrationMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial envelopes for critical Gaussian averages in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

namespace Critical
open Conditional (gaussian)
open Expansion (Noise)
open Finset (range)
variable {n m i j N : ℕ} {h t l : ℝ}

def shift (h : ℝ) (Z : Noise n) := h^2 * colSq Z + h * (2 * Z 0)

def envelope (Z : Noise n) := 6*(1 + colSq Z)

def score (m : ℕ) (Z : Noise n) : ℝ :=
  if m = 0 then 1 else if m = 1 then Z 0 else (Z 0)^2 - 1

theorem envelope_sq (Z : Noise n) :
    0 ≤ colSq Z ∧ (Z 0)^2 ≤ colSq Z ∧ |Z 0| ≤ 1 + colSq Z := by
  have hh : (Z 0)^2 ≤ colSq Z := Finset.single_le_sum (f:= fun i => Z i ^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  exact ⟨(sq_nonneg _).trans hh,hh,abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (Z 0 + 1),sq_nonneg (Z 0 - 1)])⟩


theorem envelope_one (Z : Noise n) : 1 ≤ envelope Z := by
  unfold envelope
  linarith [(envelope_sq Z).1]

theorem score_bound (m : ℕ) (Z : Noise n) : |score m Z| ≤ envelope Z := by
  obtain ⟨h₀,h₁,h₂⟩ := envelope_sq Z
  unfold score envelope
  split
  · rw [abs_one]; linarith
  split
  · linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (Z 0)]

theorem shift_bound (hh : h ∈ Icc (0:ℝ) 1) (Z : Noise n) :
    2 * |shift h Z| ≤ h * envelope Z := by
  obtain ⟨h₀,_,h₂⟩ := envelope_sq Z
  have h₁ := hh.1
  rw [shift,envelope]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ h^2*colSq Z),abs_mul,abs_mul,abs_of_nonneg h₁,
    abs_of_nonneg zero_le_two]
  have he := mul_le_mul_of_nonneg_right (pow_le_of_le_one h₁ hh.2 (by decide : 2 ≠ 0)) h₀
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₁]


theorem envelope_power (n j : ℕ) :
    Integrable (fun Z : Noise n => envelope Z ^ j) (gaussian 0) := by
  have hi : Integrable (fun Z : Noise n => colSq Z ^ j) (gaussian 0) :=
    (Scale.chi_power_integrable (n+2) j).comp_measurable (by unfold colSq; fun_prop)
  apply (((integrable_const (1:ℝ)).add hi).const_mul (12^j)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold envelope colSq; fun_prop)
  filter_upwards with Z
  have hz := (envelope_sq Z).1
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (envelope_one Z)) _)]
  change envelope Z ^ j ≤ 12^j * (1 + colSq Z^j)
  rcases le_or_gt (colSq Z) 1 with hl|hl
  · have hp : envelope Z ≤ 12 := by unfold envelope; linarith
    exact (pow_le_pow_left₀ (zero_le_one.trans (envelope_one _)) hp j).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hp : envelope Z ≤ 12*colSq Z := by unfold envelope; linarith
    apply (pow_le_pow_left₀ (zero_le_one.trans (envelope_one _)) hp j).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)


theorem strength_shift (ht : 0 < t) (Z : Noise n) :
    strength (shifted t Z) = t*√(1+shift (1/t) Z) := by
  have he : colSq (shifted t Z) = t^2 + 2*t*Z 0 + colSq Z := by
    simp [shifted,colSq,Pi.single_apply,add_sq,Finset.sum_add_distrib,
      ite_pow,ite_mul,mul_ite]
  rw [strength,he]
  conv_rhs => lhs; rw [← sqrt_sq ht.le]
  rw [← sqrt_mul (sq_nonneg _)]
  congr 1
  unfold shift
  field_simp
  ring


theorem scaled_continuous (hc : Continuous U) (B l : ℝ) : Continuous (scaled U B l) :=
  (taper_smooth _).continuous.mul (hc.comp (continuous_id.div_const B))

theorem heat_score (n : ℕ) (hm : m ≤ 2) (hc : Continuous U) (hB : 0 < B)
    (hl : 0 < l) (ht : 0 < t) :
    let F := fun Z : Noise n => scaled U B l (strength (shifted t Z)) * score m Z
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = iteratedDeriv m (heat n (scaled U B l)) t := by
  intro F
  let f := scaled U B l
  have hc' := scaled_continuous hc B l
  have hs : ∀ r > 2*(B*l), scaled U B l r = 0 := by
    intro r hr; rw [scaled,taper_eq_zero (by positivity) hr.le,zero_mul]
  have hp := positive_radial hc' hs
  have hn := positive_radial hc'.neg (R := 2*(B*l))
    (fun r hr => by change -scaled U B l r = 0; rw [hs r hr,neg_zero])
  have he : (fun r => max (f r) 0) - (fun r => max (-f r) 0) = f := by
    funext r
    simp only [Pi.sub_apply]
    rcases le_total (f r) 0 with hh|hh
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]; ring
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
  change RadialWeight (fun r => max (-f r) 0) at hn
  change RadialWeight (fun r => max (f r) 0) at hp
  unfold F
  interval_cases m
  · have hi := (heat_integrable n hp t).sub (heat_integrable n hn t)
    have hk : Integrable (fun Z : Noise n => f (strength (shifted t Z))) (gaussian 0) := by
      conv => enter [1, Z]; rw [← he]
      exact hi
    simpa [score,heat,f] using And.intro hk (rfl : (∫ Z : Noise n,
      f (strength (shifted t Z)) ∂gaussian 0) = heat n f t)
  · have hh := heat_deriv_sub n hp hn ht
    rw [he] at hh
    simpa [f,score,iteratedDeriv_succ] using hh
  · have hh := heat_deriv2_sub n hp hn ht
    rw [he] at hh
    simpa [f,score,iteratedDeriv_succ] using hh

end Critical
end CLRT.Annulus

