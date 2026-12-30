module
public import CLRT.SlopeReserveWindow
public import CLRT.ExactFavorLoss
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


variable {δ E : ℝ} {p : ℝ × ℝ}

variable {w R : ℝ}


private theorem close_sqrt (hz : 0<z) (ht : 1 ≤ t) (hE : 0 < E)
    (hy : |y-limit z 0| ≤ E/t^2) : z ≤ Real.sqrt y + (E/z)/t := by
  have ht' := one_pos.trans_le ht
  by_cases hh : z ≤ Real.sqrt y
  · exact hh.trans (le_add_of_nonneg_right (by positivity))
  have he : z^2 - y ≤ E/t := by
    apply le_trans _ (div_le_div_of_nonneg_left hE.le ht' (by nlinarith : t ≤ t^2))
    simpa only [limit,zero_pow two_ne_zero,sub_zero,mul_one,neg_sub] using
      (neg_le_abs (y-limit z 0)).trans hy
  rw [← sub_le_iff_le_add',le_div_iff₀ ht',le_div_iff₀ hz]
  have hw : (z-Real.sqrt y)*z ≤ z^2-y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (sqrt_nonneg y),
      sq_sqrt' (x:=y),le_max_left y 0]
  nlinarith only [(le_div_iff₀ ht').mp (hw.trans he)]

/-- Uniform fixed-band inputs to the shell integral in `sec:invariant`. -/
theorem fixed_inputs (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hH : zStar hα^2 < H) (hη : H < η) (hη' : η ≤ 1) :
    ∃ E δ c M : ℝ, 0 < E ∧ 0 < δ ∧ 0 < c ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
      (∀ t ≥ L, Fit n α 0 H t (limit (zStar hα) 0) E δ) ∧
      (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b →
        (η*b ≤ t ∨ 3*b ≤ a) → 0 < conditional n α 0 H L a b t) ∧
      (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → b ≤ t → a ≤ 3*b →
        c*a^2*cosh (a*zStar hα)/(t^2*(1+b*t)) ≤ conditional n α 0 H L a b t) ∧
      (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b →
        -(M*a^2*exp (M*a)) ≤ conditional n α 0 H L a b t) := by
  have hz := (zStar_spec hα).1
  have hℓ : (0:ℝ) ∈ Ico 0 (1/4) := by constructor <;> norm_num
  obtain ⟨E,δ,k,hE,hδ,hk,he⟩ := localized_bounds n hα hℓ hH hη
  obtain ⟨c,hc,hkd⟩ := Reserve.kd_shell n hz (div_pos hE hz).le
  let μ := (chiSqLaw (n+1)).real (band 1)
  have hp : 0 < μ := band_pos n le_rfl
  let U := √(2*limit (zStar hα) 0) + 2
  let M := max (U^2) U
  have hu : 0 < U := by unfold U; positivity
  have hm : 0 < M := lt_max_of_lt_right hu
  refine ⟨E,δ,k*μ*c,M,hE,hδ,by positivity,hm,?_⟩
  filter_upwards [he,eventually_ge_atTop (3*zStar hα)] with L hL h₀
  refine ⟨hL.1,?_,?_,?_⟩
  · intro t ht a b ha hb hg
    have hf := hL.1 t ht
    have ht' := one_pos.trans_le hf.time
    have hl := band_pos n hf.cal.base
    have hs := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
    have hs' := sphereF_pos (0:Fin (n+2+2)) (le_refl (0:ℝ))
    have hc' : 0 < a^2 * (sphereF (0:Fin (n+2+2)) 0 + sphereF (0:Fin (n+2+2)) 0) /
        (4*((n:ℝ)+2)) := by positivity
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos hk hl) hc')
      (mul_pos (sq_pos_of_pos ht') hs)) (hL.2 t ht a b ha hb hg _ hc'.le
        (fun d hd y _ => kd_lower n ha _ _ (zero_le_one.trans (hf.cal.base.trans hd.1))))
  · intro t ht a b ha hb hbt hab
    have hf := hL.1 t ht
    have ht' := one_pos.trans_le hf.time
    have hs := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
    apply le_trans _ (hL.2 t ht a b ha hb
      (Or.inl ((mul_le_of_le_one_left hb hη').trans hbt)) _ _
      (fun d hd y hy => hkd a b t y d ha hb hab hbt (h₀.trans ht)
        (close_sqrt hz hf.time hE hy) (zero_le_one.trans (hf.cal.base.trans hd.1))))
    · simp only [start,ite_true,μ]
      exact le_of_eq (by
        field_simp
        rw [mul_comm (t^2),←mul_pow,mul_div_cancel_right₀ _ hs.ne'])
    positivity
  intro t ht a b ha _
  have hh := ExactFavor.conditional_loss hL.1 ht le_rfl ha.le b
  rw [zero_mul,add_zero] at hh
  apply le_trans _ (abs_le.mp hh).1
  exact neg_le_neg (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg a))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)) (exp_pos _).le
    (by positivity))

open Reserve.Shell (factor shape)
open Conditional (gaussian)

/-- The original full-interval construction for `eq:reserve`. The
lower constant for b ≥ L is chosen before the activation threshold L. -/
theorem fixed (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hH : zStar hα^2 < H) (hη : H < η) (hη' : η ∈ Ico (1/2:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∃ ψ : Test Data,
      ψ.Binary ∧ CondSimilar α (asTest ψ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
        meanPower (knownRule n hα) a b u < meanPower ψ a b u) ∧
      (∀ a b : ℝ, 0 < a → a ≤ 3*b → L ≤ b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        c*a^2*exp (-(a^2)/2)*cosh (a*zStar hα)/(1+b)^4 ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u) ∧
      ∃ cL : ℝ, 0 < cL ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 3*b →
        ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
          cL * a^2 * exp (-(a^2)/2) * cosh (a*zStar hα)/(1+b)^4 ≤
            meanPower ψ a b u - meanPower (knownRule n hα) a b u := by
  obtain ⟨E,δ,c,M,_,_,hc,hM,hinputs⟩ := fixed_inputs n hα hH hη hη'.2.le
  have hr : 1-η ∈ Ioc (0:ℝ) (1/2) := ⟨sub_pos.mpr hη'.2,by linarith [hη'.1]⟩
  let D := Reserve.Shell.mass n 0 * factor c 0 / 2
  have hD : 0 < D := half_pos (mul_pos (Reserve.Shell.mass_pos n 0)
    (Reserve.Shell.factor_pos hc le_rfl))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Reserve.Shell.absorb n hr.1 hM hD (zStar hα))
  obtain ⟨X,hX⟩ := Reserve.shell n hr (zStar_spec hα).1 hc hM
  refine ⟨D,hD,?_⟩
  filter_upwards [hinputs,eventually_ge_atTop B,eventually_ge_atTop X,
    eventually_gt_atTop (0:ℝ)] with L hl hb' hx hL
  obtain ⟨h,h₁,h₂,h₃⟩ := hl
  have hs := rule_similar n hα h
  have hh (t : ℝ) (ht : L ≤ t) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
      (hg : (1-(1-η))*b ≤ t ∨ 3*b ≤ a) : 0 < conditional n α 0 H L a b t := by
    rw [sub_sub_cancel] at hg
    exact h₁ t ht a b ha hb hg
  obtain ⟨C,hC,hf⟩ := hX _ hx (conditional n α 0 H L)
    (fun a b u hu => (power n hα h a b u hu).1)
    (fun a b _ => conditional_inactive n α 0 H a b) hh h₂ h₃
  refine ⟨rule n hα h,rule_binary n hα h,hs,?_,?_,C,hC,?_⟩
  · intro a b u hu ha
    rw [← meanPower_abs _ a b hu, ← meanPower_abs _ a b hu,← sub_pos,
      (power n hα h _ _ u hu).2]
    exact mul_pos (exp_pos _) (hf _ _ (abs_pos.mpr ha) (abs_nonneg b) u hu).1
  · intro a b ha hab hl u hu
    have hb := (hL.trans_le hl).le
    obtain ⟨hi,he⟩ := power n hα h a b u hu
    have hp := hB b (hb'.trans hl) a ha hab u hu
    have ht := Reserve.Shell.integrated hu ha hb hc (l:=0) le_rfl (by simpa using hl) hL
      (E:=M*a^2*exp (M*a)) (by positivity) hi (fun _ => conditional_inactive n α 0 H a b)
      (fun t ht hg => hh t ht a b ha hb (Or.inl hg))
      (fun t ht hu => h₂ t ht a b ha hb hu hab) (fun t ht _ => h₃ t ht a b ha hb)
    have hv : D * shape a b (zStar hα) ≤
        ∫ T, conditional n α 0 H L a b (√(colSq T)) ∂gaussian (b • u) := by
      unfold D at hp ⊢
      linarith only [hp,ht]
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
    exact le_of_eq (by unfold shape;ring)
  intro a b ha hb hab u hu
  rcases ha.eq_or_lt with he|ha
  · subst a
    have h₀ := condSimilar_null hs (b • u)
    have h₁ := condSimilar_null (known_clrt_condSimilar n hα) (b • u)
    simp only [meanPower,zero_smul,zero_pow two_ne_zero,mul_zero,zero_mul,zero_div]
    exact sub_nonneg.mpr (h₁.trans h₀.symm).le
  rw [(power n hα h _ _ u hu).2]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    ((hf a b ha hb u hu).2 hab) (exp_pos _).le)

/-- Appendix `sec:invariant`, `eq:reserve`, with the printed
recalibration throughout the interval [1, 2]. -/
theorem invariant_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : alphaZero < α) : High.Reserve n hα := by
  obtain ⟨H,hH,hH'⟩ := exists_between ((threshold_regimes hα).2.2.mp ht)
  obtain ⟨η,hη,hη'⟩ := exists_between (max_lt hH' (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨_,_,he⟩ := fixed n hα hH ((le_max_left _ _).trans_lt hη)
    ⟨((le_max_right _ _).trans_lt hη).le,hη'⟩
  obtain ⟨_,ψ,hb,hs,hp,_,hg⟩ := he.exists
  exact ⟨ψ,hb,hs,hp,hg⟩

end CLRT.SlopeWindow

