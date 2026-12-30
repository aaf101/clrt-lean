module

public import CLRT.AnnulusHullClipKernel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive approximation on an expanding annulus in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

variable {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {U : ℕ → ℝ → ℝ} {α : ℝ}

/-- `sec:rapid`, F.2. The error from the positive part can be bounded
by any prescribed inverse power, even before integration in x and w. -/
theorem Profiles.clip_error (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ S) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ x ∈ Icc (1/2:ℝ) 3, ∀ w ∈ Icc (0:ℝ) (1/16),
      |Expansion.A n α a (clipped J (f a) B) B x w -
        Expansion.A n α a (assembled J (f a) B) B x w| ≤ C/(B^2)^(m+1) := by
  obtain ⟨p,hp,h₀⟩ := h.head a ha
  obtain ⟨C,hC,hc⟩ := bump_clip (J:=J) (A:=f a) hp h₀
    (fun i hi => h.regular a ha (i+1) hi) m
  obtain ⟨D,hD,hd⟩ := Expansion.clip_control n hα a
  refine ⟨D*C,mul_pos hD hC,fun B hB x hx w hw => ?_⟩
  rw [mul_div_assoc]
  exact hd _ (h.assembled_regular a ha B) _ (by positivity) (hc B hB) B x hx w hw

theorem Profiles.clipping (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B x w)
      (fun B x w => ∑ a ∈ S, Expansion.A n α a (assembled J (f a) B) B x w) := by
  apply matches_sum (F:=fun a B x w => Expansion.A n α a (clipped J (f a) B) B x w)
    (G:=fun a B x w => Expansion.A n α a (assembled J (f a) B) B x w)
  intro a ha
  obtain ⟨C,hC,hc⟩ := h.clip_error n hα a ha J
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB x hx w hw
  apply (hc B hB x hx w hw).trans
  rw [div_pow,one_pow,mul_add,mul_one_div]
  exact le_add_of_nonneg_right (mul_nonneg hC.le (pow_nonneg hw.1 _))


/-- `sec:rapid`, F.2. Given the single-profile expansion, a finite
mixture of nonnegative radial weights attains the prescribed order
of boundary cancellation. At the threshold the remaining linear
coefficient is the input to the profile inverse in F.3. -/
theorem clipped_profiles (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {z : ℝ}
    (hz : 1 ≤ z) {J : ℕ} (hJ : 2 ≤ J)
    (h : ∃ G, ExpansionFamily J z (Expansion.A n α) G) :
    ∃ (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ), Profiles J S f U ∧
      Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B x w)
        (fun B x w => if z = 1 then w * assembled J U B x else 0) := by
  obtain ⟨S,f,U,hf,hu⟩ := annulus_profiles n α z hz hJ h
  exact ⟨S,f,U,hf,(hf.clipping n hα).trans hu⟩

end CLRT.Annulus
