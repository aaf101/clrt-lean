module

public import CLRT.HighRateUpper
public import CLRT.HighRateWitness
public import CLRT.FirstPairBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging the fixed reserve over structural coefficients in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.High
open Rates FirstOrder Inversion

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {w : ℝ → ℝ}
  {ψ : Test Data} {d : ℝ}

private theorem band_measurable (C : Coordinates) (R H : ℝ) :
    MeasurableSet (fixedBand C R H) :=
  measurableSet_le
    (continuous_abs.measurable.comp (measurable_const.mul (coefficient_continuous C).measurable.fst))
    measurable_const

/-- Probability mass in the two-sided band used after `eq:reserve`.
Endpoints of the inner band are assigned to the complement. -/
theorem reserve_mass (C : Coordinates) (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    Tendsto (fun R => R * ∫ β in fixedBand C R 2 \ fixedBand C R 1, w β)
      atTop (𝓝 (2 * (|C.r₂/C.r₁| * w C.β₀))) := by
  have hw' : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  have ha := (fixed_band_mass C hw hn hc (show (0:ℝ) < 2 by norm_num)).sub
    (fixed_band_mass C hw hn hc zero_lt_one)
  rw [show 2*2*(|C.r₂/C.r₁| * w C.β₀) - 2*1*(|C.r₂/C.r₁| * w C.β₀) =
    2*(|C.r₂/C.r₁| * w C.β₀) by ring] at ha
  apply ha.congr'
  refine Eventually.of_forall fun R => ?_
  have hs : fixedBand C R 1 ⊆ fixedBand C R 2 := by
    unfold fixedBand
    exact fun _ hx => le_trans hx (show (1:ℝ) ≤ 2 by norm_num)
  dsimp only
  rw [setIntegral_sdiff (band_measurable C R 1) hw'.integrableOn hs,mul_sub]

private theorem profile_value {k : ℕ} (φ : Test Data) (R : ℝ) (x : ℝ × ℝ)
    {u : Fin k → ℝ} (hu : colSq u = 1) (j : Fin k) :
    profile (asTest φ k) R x = 1 - meanPower φ (R*x.1) (R*x.2) u := by
  have he : missAt (asTest φ k) (R*x.1,R*x.2) =ᵐ[directions k]
      fun _ => 1 - meanPower φ (R*x.1) (R*x.2) u :=
    (directions_unit j).mono fun _ hv =>
      congrArg (fun a => 1-a) (meanPower_independent φ _ _ hv hu)
  rw [profile,avgMiss,integral_congr_ae he,integral_const,probReal_univ,one_smul]

private theorem band_wap (h : Witness n hα ψ d) (C : Coordinates)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) {R : ℝ} (hr : 4 ≤ R) :
    d/R^4 * (∫ β in fixedBand C R 2 \ fixedBand C R 1, w β) ≤
      fixedWAP C w (asTest ψ (n+2)) R - fixedWAP C w (clrtLevel n hα).1 R := by
  have hw : Integrable w volume := by
    by_contra hw
    exact zero_ne_one ((integral_undef hw).symm.trans hi)
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  let F := fun φ : Test Data => fun β => profile (asTest φ (n+2)) R (coefficient C β)*w β
  have hf (φ) : Integrable (F φ) volume := density_integral hi
    ((profile_meas _ R).comp (coefficient_continuous C).measurable) (fun _ => avgMiss_mem _ _)
  have he (β) : F (knownRule n hα) β - F ψ β =
      gain (columnsLaw ((R*(coefficient C β).1) • u) ((R*(coefficient C β).2) • u))
        (asTest ψ (n+2)) (clrtLevel n hα).1 * w β := by
    unfold F
    rw [← sub_mul,profile_value _ _ _ hu 0,profile_value _ _ _ hu 0,
      sub_sub_sub_cancel_left]
    rfl
  have hg : fixedWAP C w (asTest ψ (n+2)) R - fixedWAP C w (clrtLevel n hα).1 R =
      ∫ β, F (knownRule n hα) β - F ψ β := by
    rw [integral_sub (hf _) (hf _)]
    change _ = averageError C w (clrtLevel n hα).1 R - averageError C w (asTest ψ (n+2)) R
    rw [error_eq C hi,error_eq C hi,sub_sub_sub_cancel_left]
  have hi' := (hf (knownRule n hα)).sub (hf ψ)
  rw [hg,← integral_const_mul]
  let S := fixedBand C R 2 \ fixedBand C R 1
  have hm : MeasurableSet S := (band_measurable C R 2).inter (band_measurable C R 1).compl
  refine le_trans ?_ (setIntegral_le_integral (s := S) hi' (ae_of_all _ fun β => ?_))
  · apply setIntegral_mono_on (hw.const_mul _).integrableOn hi'.integrableOn hm
    intro β hβ
    change |R*(coefficient C β).1| ≤ 2 ∧ ¬ |R*(coefficient C β).1| ≤ 1 at hβ
    have hq : (R*(coefficient C β).1)^2 + (R*(coefficient C β).2)^2 = R^2 := by
      rw [mul_pow,mul_pow,← mul_add,coefficient_unit,mul_one]
    rw [Pi.sub_apply,he]
    exact mul_le_mul_of_nonneg_right (h.band R hr _ _ hq ⟨(not_le.mp hβ.2).le,hβ.1⟩ u hu) (hn β)
  · change 0 ≤ F (knownRule n hα) β - F ψ β
    rw [he]
    exact mul_nonneg (feasible_nonneg (h.rule C).feasible _ _ u hu) (hn β)

/-- `thm:rates` (ii). The fixed binary rule attaining the pointwise
invariant order also attains the weighted order. -/
theorem Witness.A_lower (h : Witness n hα ψ d) (C : Coordinates) (hw : Measurable w)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀)
    (hp : 0 < w C.β₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      let g := fixedWAP C w (asTest ψ (n+2)) R - fixedWAP C w (clrtLevel n hα).1 R
      c/R^5 ≤ g ∧ g ≤ A C n hα w R := by
  let p := |C.r₂/C.r₁| * w C.β₀
  have hp' : 0 < p := mul_pos (abs_pos.mpr (div_ne_zero C.hr₂ C.hr₁)) hp
  have ht := reserve_mass C hw hn hi hc
  refine ⟨d*p,mul_pos h.positive hp',?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    ht.eventually (lt_mem_nhds (show p < 2*p by linarith))] with R hr hm
  have hR : 0 < R := by linarith
  refine ⟨le_trans ?_ (band_wap h C hn hi hr),Floor.le_A C n hα hn hi (h.rule C).feasible R⟩
  rw [show d*p/R^5 = d/R^4 * (p/R) by field_simp]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hR).mpr hm.le)
    (div_nonneg h.positive.le (by positivity))

end CLRT.High
