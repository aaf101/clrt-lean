module

public import CLRT.ABCLagGamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform gamma expansions in `eq:ABC`

The variable scale stays in a common complex neighborhood. The
principal branch yields the power with exponent twice the shape
in the gain formula, without any ambiguity from squaring the scale.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra
namespace CLRT.ABC

variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε D v : ℝ}

private theorem square_power {z : ℂ} (hz : 0 < z.re) (ω : ℂ) :
    (z*z)^ω = z^(2*ω) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have he : (Complex.log z * 2).im = z.arg * 2 := by
    simp [Complex.mul_im,Complex.log_im]
  rw [Complex.cpow_mul (x := z) (y := 2) ω (by linarith) (by linarith), Complex.cpow_two,sq]

/-- The normalized gain integral approaches the stated gamma factor
uniformly in the scale and angle. -/
theorem H_expansion (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ Lag.region D) (hk : IsCompact U) (hi : U ⊆ V)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ P : ℝ in atTop, ∀ z ∈ U, ∀ x ∈ Icc (0:ℝ) v,
      ‖strip (fun y => 1-1/y) (fun y => H s w ν D y k P x) ν P z -
        A s w z 0 x * (2 * (Real.pi:ℂ) * z)^(-((k:ℂ)/2)) *
        Complex.Gamma (exponent ν z) * z^(2*exponent ν z)‖ ≤ η := by
  have hh := Lag.gain_profile D k
  filter_upwards [hh.uniform h hw hd hν hv he hr hk hi hη] with P hP
  intro z hz x hx
  have hp := hd.trans (hr (hi hz)).1
  have ht := hP z hz x hx
  rw [Lag.leading_complex (exponent_pos hν hp)
    (hh.decay z (hr (hi hz)) 0 (left_mem_Icc.mpr hd.le)),Complex.ofReal_zero,sub_zero,
    one_div, inv_inv,square_power hp,mul_comm _ (Complex.Gamma _),← mul_assoc] at ht
  exact ht

/-- Each normalized conditional loss integral approaches the corresponding
gamma factor, with no additional power from the change of variables. -/
theorem Ji_expansion (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : 0 < D) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hr : V ⊆ Lag.region D) (hk : IsCompact U) (hi : U ⊆ V)
    (i : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ P : ℝ in atTop, ∀ z ∈ U, ∀ x ∈ Icc (0:ℝ) v,
      ‖strip id (fun y => Ji s w ν D y i P x) ν P z -
        A s w z 0 x * z^i * Complex.Gamma (exponent ν z)‖ ≤ η := by
  filter_upwards [(Lag.loss_profile D i).uniform h hw hd hν hv he hr hk hi hη] with P hP
  intro z hz x hx
  have hp := hd.trans (hr (hi hz)).1
  have ht := hP z hz x hx
  rw [Lag.leading_complex (exponent_pos hν hp)
    (show 0 < (1:ℂ).re from zero_lt_one),div_one,Complex.one_cpow,one_mul] at ht
  exact ht

/-- `eq:ABC`. Both gamma expansions hold on one open neighborhood of the
whole scale interval and uniformly down to angle zero. -/
theorem lag_expansions (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ scales L ⊆ U ∧ U ⊆ V ∧
      ∀ k i : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ P : ℝ in atTop, ∀ z ∈ U, ∀ x ∈ Icc (0:ℝ) v,
        ‖strip (fun y => 1-1/y) (fun y => H s w ν D y k P x) ν P z -
          A s w z 0 x * (2 * (Real.pi:ℂ) * z)^(-((k:ℂ)/2)) *
          Complex.Gamma (exponent ν z) * z^(2*exponent ν z)‖ ≤ η ∧
        ‖strip id (fun y => Ji s w ν D y i P x) ν P z -
          A s w z 0 x * z^i * Complex.Gamma (exponent ν z)‖ ≤ η := by
  have ho := h.opened.inter (Lag.region_open D)
  have hi := subset_inter h.contains (Lag.scales_region hd.2)
  obtain ⟨U,ho',hi',hk,hu⟩ := shrink_scales ho hi
  have h' := h.restrict ho hi inter_subset_left
  have hw' := hw.restrict (show V ∩ Lag.region D ⊆ V from inter_subset_left)
  refine ⟨U,ho',hi',(subset_closure.trans hu).trans inter_subset_left,?_⟩
  intro k i η hη
  filter_upwards [H_expansion h' hw' hd.1 hν hv he inter_subset_right hk hu k hη,
    Ji_expansion h' hw' hd.1 hν hv he inter_subset_right hk hu i hη] with P hH hJ
  intro z hz x hx
  exact ⟨hH z (subset_closure hz) x hx,hJ z (subset_closure hz) x hx⟩

end CLRT.ABC
