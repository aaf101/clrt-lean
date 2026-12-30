module
public import CLRT.SlopeReserveWindowDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


theorem band_pos (n : ℕ) (hl : 1 ≤ l) : 0 < (chiSqLaw (n+1)).real (band l) :=
  ENNReal.toReal_pos
    ((chiSqLaw_interval n (zero_le_one.trans hl) (lt_add_one l)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)

theorem mass_int (n : ℕ) (l s A : ℝ) :
    IntegrableOn (fun d => cdf (A-s*d)) (band l) (chiSqLaw (n+1)) :=
  (cdf_cont.comp (show Continuous (fun d => A-s*d) by fun_prop)).continuousOn.integrableOn_compact
    (band_compact l)

theorem mass_mono (n : ℕ) {s A u B : ℝ}
    (h : ∀ d ∈ band l, A-s*d ≤ B-u*d) : mass n l s A ≤ mass n l u B :=
  setIntegral_mono_on (mass_int n l s A) (mass_int n l u B) (band_meas l)
    fun d hd => cdf_mono (h d hd)

theorem mass_strict (n : ℕ) (hl : 1 ≤ l) {s A u B : ℝ}
    (h : ∀ d ∈ band l, A-s*d < B-u*d) (hp : ∀ d ∈ band l, 0 < B-u*d) :
    mass n l s A < mass n l u B := by
  let g := fun d => cdf (B-u*d)-cdf (A-s*d)
  have hg : Continuous g := (cdf_cont.comp (by fun_prop :
    Continuous (fun d => B-u*d))).sub (cdf_cont.comp (by fun_prop : Continuous (fun d => A-s*d)))
  obtain ⟨d₀,h₀,hw⟩ := (band_compact l).exists_isMinOn
    (show (band l).Nonempty from ⟨l,le_rfl,(lt_add_one _).le⟩) hg.continuousOn
  have hv : 0 < g d₀ := sub_pos.mpr (cdf_strict (hp _ h₀) (h _ h₀))
  rw [←sub_pos,mass,mass,←integral_sub (mass_int n l u B) (mass_int n l s A)]
  have hi := setIntegral_mono_on (integrable_const (g d₀))
    ((mass_int n l u B).sub (mass_int n l s A)) (band_meas l) (fun d hd => hw hd)
  rw [setIntegral_const,smul_eq_mul] at hi
  exact (mul_pos (band_pos n hl) hv).trans_le hi

theorem Calibrated.lt_iff (h : Calibrated n l m s A) :
    A < B ↔ m < mass n l s B := by
  refine ⟨fun hB => h.equal.symm.trans_lt (mass_strict n h.base
    (fun d _ => sub_lt_sub_right hB (s*d)) (fun d hd =>
      (h.pos d hd).trans (sub_lt_sub_right hB _))),?_⟩
  intro hb
  exact lt_of_not_ge fun h' => hb.not_ge ((mass_mono n
    (fun _ _ => sub_le_sub_right h' _)).trans h.equal.le)

theorem Calibrated.eq (h : Calibrated n l m s A) : intercept n l m s = A := by
  have he : ∃ A, Calibrated n l m s A := ⟨A,h⟩
  have h' := he.choose_spec
  rw [intercept,dite_eq_left he]
  exact le_antisymm (le_of_not_gt fun hlt => (h.lt_iff.mp hlt).ne h'.equal.symm)
    (le_of_not_gt fun hlt => (h'.lt_iff.mp hlt).ne h.equal.symm)

theorem Calibrated.shift (h : Calibrated n l m s A) (hs : s ≤ u)
    (hp : ∀ d ∈ band l, u-s < A-s*d) :
    Calibrated n l m u (intercept n l m u) ∧
    intercept n l m u ∈ Icc (A+(u-s)*l) (A+(u-s)*(l+1)) := by
  have hc : Continuous (mass n l u) :=
    continuous_parametric_integral_of_continuous (μ := chiSqLaw (n+1))
      (f := fun x d => cdf (x-u*d))
      (cdf_cont.comp (show Continuous (fun p : ℝ × ℝ => p.1-u*p.2) by fun_prop))
      (band_compact l)
  have h₁ : mass n l u (A+(u-s)*l) ≤ m := (mass_mono n (fun d hd => by
    nlinarith only [mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hs)])).trans h.equal.le
  have h₂ : m ≤ mass n l u (A+(u-s)*(l+1)) := h.equal.ge.trans (mass_mono n (fun d hd => by
    nlinarith only [mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hs)]))
  obtain ⟨B,hB,hb⟩ := intermediate_value_Icc (show A+(u-s)*l ≤ A+(u-s)*(l+1) by
    nlinarith) hc.continuousOn ⟨h₁,h₂⟩
  have h' : Calibrated n l m u B := by
    refine ⟨h.base,hb,fun d hd => ?_⟩
    nlinarith only [hp d hd,hB.1,mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hs)]
  rw [h'.eq]
  exact ⟨h',hB⟩

theorem Calibrated.fixed (h : Calibrated n 1 m s A) :
    SlopeReserve.Calibrated n m s A := by
  have he : band 1 = SlopeReserve.strip := by norm_num [band,SlopeReserve.strip]
  exact ⟨by simpa only [mass,he,SlopeReserve.mass] using h.equal,
    fun d hd => h.pos d (he.symm ▸ hd)⟩

end CLRT.SlopeWindow

