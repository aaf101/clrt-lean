module

public import CLRT.LossApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential saving on the discarded angles in the loss

A small part of the integrable power of the angle absorbs a fixed
decrease in the scale. This leaves an ordinary integrable angular
power and the exponential moment at an earlier real scale.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace CLRT.ABC

variable {V : Set ℂ} {s : ℂ → ℂ} {ν v b M N t δ R : ℝ} {K : ℂ → ℝ → ℝ → ℂ}

private theorem angle_saving {m a d β τ P x : ℝ} (hd : 0 < d)
    (ha : m+d ≤ a) (hβ : β ≤ τ+δ*d) (hp : 0 ≤ P) (hx : x ∈ Ioc (0:ℝ) 1)
    (he : x < Real.exp (-δ*P)) :
    x^a * Real.exp (β*P) ≤ x^m * Real.exp (τ*P) := by
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 ha)
    (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_add hx.1,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.1.le _)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1.le he.le hd.le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hβ hp])

/-- `sec:logproof`. On the discarded part of a loss integral the scale
can be replaced by a strictly smaller one, uniformly over a disk. -/
theorem Profile.loss_saving (h : Profile V s id ν v b M N K)
    (ht : (t:ℂ) ∈ V) (ht' : 0 < t) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ m τ C : ℝ, -1 < m ∧ τ ∈ Ioo (0:ℝ) t ∧ 0 < C ∧
      ∀ᶠ z in 𝓝 (t:ℂ), ∀ P ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) v, ¬keepAt v δ R P x →
        ‖(x:ℂ)^(s z)‖ * ‖K z P x‖ ≤ C * x^m * Real.exp (τ*P) := by
  obtain ⟨m,hm,hms⟩ := exists_between (h.strip_s _ ht).1
  let d := ((s t).re-m)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hms)
  have hs : m+d < (s t).re := by unfold d; linarith
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (max_lt ht' (sub_lt_self t (mul_pos hδ hd)))
  let β := τ+δ*d
  have hβ : t < β := by unfold β; linarith [(max_lt_iff.mp hτ).2]
  obtain ⟨C,hC,hk⟩ := h.local_upper ht hβ
  let D := Real.exp ((β-τ)*R)
  have hD : 1 ≤ D := Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr
    (hτ'.trans hβ).le) hR.le)
  refine ⟨m,τ,C*D,hm,⟨(max_lt_iff.mp hτ).1,hτ'⟩,mul_pos hC (zero_lt_one.trans_le hD),?_⟩
  have hc := Complex.continuous_re.continuousAt.comp (h.analytic_s _ ht).continuousAt
  filter_upwards [hk,hc.eventually (eventually_gt_nhds hs)] with z hz hz'
  intro P hp x hx he
  have hx₁ : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.trans h.angle.2.le⟩
  have ha : m+d ≤ (s z).re := le_of_lt hz'
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  refine (mul_le_mul_of_nonneg_left (hz P hp x (Ioc_subset_Icc_self hx))
    (Real.rpow_nonneg hx.1.le _)).trans ?_
  rw [mul_left_comm, mul_assoc C D, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [mul_assoc D]
  rcases lt_or_ge P R with hP|hP
  · rw [mul_left_comm D]
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx.1 hx₁.2 (by linarith))
      _ (Real.exp_pos _).le (Real.rpow_nonneg hx.1.le _)
    unfold D
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hP.le (sub_nonneg.mpr (hτ'.trans hβ).le)])
  have hh : x < Real.exp (-δ*P) := lt_of_not_ge fun h' => he ⟨hx,hP,h'⟩
  exact (angle_saving hd ha (le_refl β) hp hx₁ hh).trans
    (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le) hD)

variable {τ l : ℝ}

private theorem split_bound (hτ : 0 < τ) (hl : τ < l) {q X : ℝ} :
    τ*q/2 + (l-τ)/(4*l)*(q+X) ≤ max (l*q/2) ((q+X)/4) := by
  have hp := hτ.trans hl
  have hu := mul_le_mul_of_nonneg_left (le_max_left (l*q/2) ((q+X)/4)) hτ.le
  have hv := mul_le_mul_of_nonneg_left (le_max_right (l*q/2) ((q+X)/4)) (sub_nonneg.mpr hl.le)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,← mul_assoc l ((l-τ)/(4*l)), show l * ((l-τ)/(4*l)) = (l-τ)/4 by
    field_simp]
  linarith only [hu,hv]

/-- On discarded arguments a fixed scale increase suffices to
replace the phase by q/2, or by a subcritical Gaussian exponent. -/
theorem loss_phase_split (hτ : 0 < τ) (hl : τ < l) (hδ : 0 < δ) (c R : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, ∀ q X P x : ℝ, 0 ≤ q → 0 ≤ X → x ∈ Ioc (0:ℝ) v →
      |P-q/2| ≤ 2 * Real.sqrt x * (q+X+c) → ¬keepAt v δ R P x →
      τ*P ≤ max (l*q/2) ((q+X)/4) + C := by
  have hp := hτ.trans hl
  let γ := (l-τ)/(4*l)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hl) (by positivity)
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hδ)).sqrt.const_mul (2*τ)
  simp only [Real.sqrt_zero,mul_zero] at ht
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds hγ))
  refine ⟨max (τ*max R B) (γ*c),?_⟩
  intro q X P x hq hX hx he hn
  rcases le_total P (max R B) with hP|hP
  · exact le_add_of_nonneg_of_le (le_max_of_le_left (by positivity))
      ((mul_le_mul_of_nonneg_left hP hτ.le).trans (le_max_left _ _))
  have hu : x < Real.exp (-(δ*P)) := by
    rw [← neg_mul]
    exact lt_of_not_ge fun h => hn ⟨hx,(le_max_left _ _).trans hP,h⟩
  have hd : 2 * τ * Real.sqrt x ≤ γ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.le)
      (by positivity : 0 ≤ 2*τ)).trans (le_of_lt (hB P ((le_max_right _ _).trans hP)))
  refine le_trans ?_ (add_le_add (split_bound (q := q) (X := X) hτ hl) (le_max_right _ (γ*c)))
  change τ*P ≤ τ*q/2 + γ*(q+X) + γ*c
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).2 hτ.le,
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ q+X+c)]

end CLRT.ABC
