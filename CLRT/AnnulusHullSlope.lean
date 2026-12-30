module

public import CLRT.AnnulusHullClipped
public import CLRT.AnnulusSlope
import all CLRT.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative lower bound on the smaller annulus in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

open MeasureTheory Real WithLp
open Conditional (gaussian)
variable {n : ℕ} {a B t y d r : ℝ} {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ}
  {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

private theorem central_geometry (hB : 8 ≤ B) (ht : t ∈ Icc (5*B/4) (7*B/4))
    (Z : Fin (n+2) → ℝ) (hZ : strength Z < 1) :
    let V := shifted t Z
    strength V / B ∈ Icc (9/8:ℝ) (15/8) ∧ 0 < strength V ∧ strength V ≤ 2 * V 0 := by
  intro V
  have hnoise : |Z 0| < 1 :=
    ((norm_le_pi_norm Z 0).trans (sup_norm_le_sqrt Z)).trans_lt hZ
  have hl : t-1 ≤ V 0 := by
    simp only [V,shifted,Pi.add_apply,Pi.single_eq_same]
    linarith [(abs_lt.mp hnoise).1]
  have hx : V 0 ≤ strength V :=
    (le_abs_self _).trans ((norm_le_pi_norm V 0).trans (sup_norm_le_sqrt V))
  have hnorm (X : Fin (n+2) → ℝ) : strength X = ‖(toLp 2 X : Vec (n+2))‖ := by
    rw [strength,←norm_sq_col,sqrt_sq (norm_nonneg _)]
  have ha : strength (Pi.single (0 : Fin (n+2)) t) = t := by
    have h : 0 ≤ t := by linarith [ht.1]
    simp [strength,colSq,Pi.single_apply,ite_pow,h,sqrt_sq]
  have hu : strength V ≤ t+1 := by
    calc
      strength V ≤ strength (Pi.single (0 : Fin (n+2)) t) + strength Z := by
        rw [hnorm,hnorm,hnorm,show V = Pi.single 0 t + Z from rfl,toLp_add]
        exact norm_add_le _ _
      _ ≤ _ := by rw [ha]; linarith
  have hB' : 0 < B := by linarith
  refine ⟨⟨(le_div_iff₀ hB').mpr ?_,(div_le_iff₀ hB').mpr ?_⟩,?_,?_⟩ <;>
    linarith [ht.1,ht.2]


private def noiseBall (n : ℕ) := {Z : Fin (n+2) → ℝ | strength Z < 1}

private theorem noise_open (n : ℕ) : IsOpen (noiseBall n) := by
  unfold noiseBall
  exact isOpen_lt (by unfold strength colSq; fun_prop) continuous_const

private theorem noise_pos (n : ℕ) :
    0 < (gaussian 0).real (noiseBall n) := by
  have : (gaussian (0 : Fin (n+2) → ℝ)).IsOpenPosMeasure := gaussian_open_pos _
  have hn : (noiseBall n).Nonempty := ⟨0,by simp [noiseBall,strength,colSq]⟩
  exact ENNReal.toReal_pos ((noise_open n).measure_pos _ hn).ne' (measure_ne_top _ _)

private theorem central_kernel (h : Profiles J S f U) (ha : a ∈ S)
    (hB : 8 ≤ B) (ht : t ∈ Icc (5*B/4) (7*B/4))
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ x ∈ Icc (9/8:ℝ) (15/8), C ≤ clipped J (f a) B x)
    (hy : 0 ≤ y) (hyr : y ≤ r) (d : ℝ) (Z : Fin (n+2) → ℝ) :
    let W := fun v => clipped J (f a) B (v/B)
    (noiseBall n).indicator (fun _ => (exp (-a^2/2)*C*(a/2)^2/2)*(r-y)) Z ≤
      kernelL a W r d (shifted t Z) - kernelL a W y d (shifted t Z) := by
  intro W
  have hw : RadialWeight W := h.radial a ha (by linarith)
  apply le_trans _ (kernelL_gap hw _ a d hy hyr)
  have hs := sub_nonneg.mpr hyr
  by_cases hz : Z ∈ noiseBall n
  · rw [indicator_of_mem hz]
    obtain ⟨h₁,h₂,h₃⟩ := central_geometry hB ht Z hz
    have ha' := h.pos a ha
    have h₄ : a/2 ≤ a*shifted t Z 0 / strength (shifted t Z) := by
      rw [le_div_iff₀ h₂]
      linarith only [mul_le_mul_of_nonneg_left h₃ ha'.le]
    rw [show exp (-a^2/2)*C*(a/2)^2/2*(r-y) =
      exp (-a^2/2)*C*((a/2)^2*(r-y)/2) by ring]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hc _ h₁) (exp_pos _).le)
      _ (by positivity) (mul_nonneg (exp_pos _).le (hC.le.trans (hc _ h₁)))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₄ 2) hs) (by norm_num)
  rw [indicator_of_notMem hz]
  have hp := hw.nonneg (strength (shifted t Z)) (sqrt_nonneg _)
  positivity


/-- `sec:rapid`, F.4. On the smaller annulus each selected shift gives
a strictly positive lower slope, uniformly in both quadratic statistics. -/
theorem Profiles.shift_gap (h : Profiles J S f U) (a : ℝ) (ha : a ∈ S) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℝ in atTop,
      ∀ t ∈ Icc (5*B/4) (7*B/4), ∀ y r d : ℝ, 0 ≤ y → y ≤ r →
        let W := fun v => clipped J (f a) B (v/B)
        c*(r-y) ≤ reduced (n:=n) (tilted a W) t r d - reduced (n:=n) (tilted a W) t y d := by
  obtain ⟨C,hC,hc⟩ := h.central a ha
  have hm := noise_pos n
  have hp := h.pos a ha
  refine ⟨(gaussian 0).real (noiseBall n) * (exp (-a^2/2)*C*(a/2)^2/2),by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop (8:ℝ)] with B h' hB t ht y r d hy hyr
  intro W
  have hw : RadialWeight W := h.radial a ha (by linarith)
  obtain ⟨hi,he⟩ := formula_L (n:=n) hw a t r d
  obtain ⟨hi',he'⟩ := formula_L (n:=n) hw a t y d
  have hm' := (noise_open n).measurableSet
  have hm'' := integral_mono ((integrable_const _).indicator hm') (hi.sub hi')
    (fun Z => central_kernel h ha hB ht hC h' hy hyr d Z)
  rw [integral_indicator_const _ hm',smul_eq_mul,← mul_assoc] at hm''
  rw [he,he',← integral_sub hi hi']
  exact hm''

end CLRT.Annulus
