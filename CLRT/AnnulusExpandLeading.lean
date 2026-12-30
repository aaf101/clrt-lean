module

public import CLRT.AnnulusExpandReplacement
public import CLRT.AnnulusHullExpansionDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}


variable {z r t d α : ℝ} {b : ℕ → ℝ} {J : ℕ}

theorem leading (n : ℕ) (a : ℝ) (hf : Supported f) (hz : 0 ≤ z) (hb : b 0 = z^2) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ annulus, ∀ w ∈ angular,
        |contrast (model n a b J f) x 0 (√w) - ∑ j ∈ Finset.range J,
          w^(j+1) * (coeff z (j+1) a * f x)| ≤ C * w^(J+1) := by

  let g := fun w => Scalar.ratio (a*√(1-w)) z
  have hg (w : ℝ) (hw : w ∈ angular) : ContDiffAt ℝ ∞ g w := by
    have hn := (sub_pos.mpr (hw.2.trans_lt (by norm_num : (1/16:ℝ)<1))).ne'
    unfold g Scalar.ratio
    fun_prop (disch := exact hn)
  have hh : ContinuousOn (iteratedDeriv (J+1) g) angular := by
    intro w hw
    have hd := (hg w hw).continuousAt_iteratedFDeriv (k := J+1) (by simp)
    simp_rw [show iteratedDeriv (J+1) g = fun w => iteratedFDeriv ℝ (J+1) g w (fun _ => 1) by
      ext; exact iteratedDeriv_eq_iteratedFDeriv]
    exact (hd.eval continuousAt_const).continuousWithinAt
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 3)).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine ⟨((|L|+1)/(J+1).factorial)*(|K|+1),by positivity,?_⟩
  intro x hx w hw
  have hs : Icc 0 w ⊆ angular := Icc_subset_Icc_right hw.2
  have ht := taylor_bound J hw.1 (fun x h => hg x (hs h))
    (fun x h => (hL x (hs h)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  rw [Finset.sum_range_succ',add_comm,pow_zero,Nat.factorial_zero,iteratedDeriv_zero,
    Nat.cast_one,div_one,one_mul,← sub_sub] at ht
  have hs' : ∑ j ∈ Finset.range J, w^(j+1) * (coeff z (j+1) a * f x) =
      (∑ j ∈ Finset.range J, w^(j+1) * (iteratedDeriv (j+1) g 0 / ((j+1).factorial:ℝ))) * f x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [taylor z a (Nat.succ_pos j),mul_assoc]
  have hm (t : ℝ) (ht : t ∈ angular) :
      model n a b J f ((x,√t),0) = g t*f x := by
    have h1 : (√t)^2 ≤ 1 := (sq_sqrt ht.1).trans_le (ht.2.trans (by norm_num))
    simp only [model,Function.comp_apply,trialPoint,zero_div,poly_zero,hb,
      mix_zero n a _ z f (annulus_pos hx) hz h1,sq_sqrt ht.1]
    rfl
  have h0 := hm 0 angular_zero
  rw [sqrt_zero] at h0
  rw [contrast,hm w hw,h0,hs',← sub_mul,← sub_mul,abs_mul]
  have hw' := hw.1
  exact (mul_le_mul ht ((hK x hx).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  

open scoped Classical

def operator (n : ℕ) (z : ℝ) (b : ℕ → ℝ) (J : ℕ) (a : ℝ) (j l : ℕ)
    (f : ℝ → ℝ) (x : ℝ) :=
  if l = 0 then coeff z j a * f x
  else if x ∈ annulus then mixed (model n a b J f) l j x else 0

theorem operator_zero (n : ℕ) (z : ℝ) (b : ℕ → ℝ) (J : ℕ) (a : ℝ) (j : ℕ)
    (f : ℝ → ℝ) (x : ℝ) :
    operator n z b J a j 0 f x = coeff z j a * f x := by rw [operator,ite_eq_left rfl]

theorem model_mixed (n : ℕ) (hz : 0 < z) (a : ℝ)
    (hb : b 0 = z^2) (J : ℕ) (hf : Supported f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ x ∈ annulus, ∀ w ∈ angular,
      |contrast (model n a b J f) x (1/B) (√w) - ∑ j ∈ Finset.range J, w^(j+1) *
        (∑ l ∈ Finset.range (J+1), (1/B^2)^l * operator n z b J a (j+1) l f x)| ≤
        C*((1/B^2)^(J+1) + w^(J+1)) := by
  have hc := sq_pos_of_pos hz
  obtain ⟨δ,hδ,hedge⟩ := window_edge hc hb J
  obtain ⟨C,hC,hc'⟩ := mixed_increment (window_open b J _) (model_smooth n a b J hc hf)
    (window_center hc hb J) hedge (model_even_u n a b J hf) (model_even_h n a b J f)
    (hδ.2.trans (by norm_num)) J
  obtain ⟨K,hK,hk⟩ := leading n a hf hz.le hb J
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [scale_small hδ.1] with B hB x hx w hw
  have hh := hc' x hx _ (sqrt_angular hw) _ hB.1
  rw [sq_sqrt hw.1,div_pow,one_pow] at hh
  have h0 := hk x hx w hw
  have he : ∑ j ∈ Finset.range J, w^(j+1) *
      (∑ l ∈ Finset.range (J+1), (1/B^2)^l * operator n z b J a (j+1) l f x) =
      (∑ j ∈ Finset.range J, w^(j+1) * (coeff z (j+1) a * f x)) +
      ∑ j ∈ Finset.range J, w^(j+1) * ∑ l ∈ Finset.range J,
        (1/B^2)^(l+1) * mixed (model n a b J f) (l+1) (j+1) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ',mul_add,add_comm]
    simp [operator,hx]
  rw [he]
  have hh' := (abs_add_le _ _).trans (add_le_add hh h0)
  have hh'' := hh'.trans (show C * ((1/B^2)^(J+1) + w^(J+1)) + K * w^(J+1) ≤
      (C+K) * ((1/B^2)^(J+1) + w^(J+1)) from by
        nlinarith only [mul_nonneg hK.le
          (pow_nonneg (div_nonneg zero_le_one (sq_nonneg B)) (J+1))])
  convert hh'' using 2
  ring


theorem estimate (n : ℕ) {hα : α ∈ Ioo (0:ℝ) 1} (a : ℝ)
    (hb : calibrated n hα b J) (hf : RegularBump f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ x ∈ annulus, ∀ w ∈ angular,
      |A n α a f B x w - ∑ j ∈ Finset.range J, w^(j+1) *
        (∑ l ∈ Finset.range (J+1), (1/B^2)^l * operator n (zStar hα) b J a (j+1) l f x)| ≤
        C*((1/B^2)^(J+1) + w^(J+1)) := by
  obtain ⟨C,hC,h⟩ := model_mixed n (zStar_spec hα).1 a hb.1 J (regular_supported hf)
  obtain ⟨K,hK,k⟩ := replacement n a hb (regular_supported hf)
  refine ⟨K+C,by positivity,?_⟩
  filter_upwards [h,k] with B he he' x hx w hw
  rw [add_mul]
  apply (abs_sub_le _ _ _).trans
  have hh := hw.1
  exact add_le_add ((he' x hx w hw).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hK.le)) (he x hx w hw)

end Expansion

end CLRT.Annulus

