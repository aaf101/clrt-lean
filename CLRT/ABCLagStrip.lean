module

public import CLRT.ABCLagDefs
public import CLRT.ABCAnalyticPower
import Mathlib.Tactic.Ring

/-! Normalized amplitudes for `eq:ABC` and `lem:singularity`. -/

@[expose] public section
noncomputable section
open Set CLRT.Volterra
namespace CLRT.ABC

/-- Remove the leading exponential and inverse power from a lag integral. -/
def strip (f K : ℂ → ℂ) (ν P : ℝ) (z : ℂ) :=
  Complex.exp (-f z * P) * (P:ℂ)^(exponent ν z) * K z

theorem unstrip (f K : ℂ → ℂ) (ν : ℝ) {P : ℝ} (hP : 0 < P) (z : ℂ) :
    Complex.exp (f z * P) * (P:ℂ)^(-exponent ν z) * strip f K ν P z = K z := by
  have h : (P:ℂ)^(exponent ν z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hP.ne'))
  rw [strip,neg_mul,Complex.exp_neg,Complex.cpow_neg]
  calc
    _ = (Complex.exp (f z * P) * (Complex.exp (f z * P))⁻¹) *
        (((P:ℂ)^exponent ν z)⁻¹ * (P:ℂ)^exponent ν z) * K z := by ring
    _ = _ := by rw [inv_mul_cancel₀ h,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul,one_mul]

/-- Uniform bounds used in the hypotheses of `lem:singularity`. -/
structure LagRegular (U : Set ℂ) (K : ℂ → ℂ) (b M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ K U
  bound : ∀ z ∈ U, ‖K z‖ ≤ M
  real : ∀ t : ℝ, (t:ℂ) ∈ U → (K t).im = 0
  lower : ∀ t : ℝ, (t:ℂ) ∈ U → b ≤ (K t).re

theorem LagRegular.mono {U W : Set ℂ} {K : ℂ → ℂ} {b M c N : ℝ}
    (h : LagRegular U K b M) (hs : W ⊆ U) (hl : c ≤ b) (hu : M ≤ N) :
    LagRegular W K c N :=
  ⟨h.analytic.mono hs,fun _ hz => (h.bound _ (hs hz)).trans hu,
    fun _ ht => h.real _ (hs ht),fun _ ht => hl.trans (h.lower _ (hs ht))⟩

end CLRT.ABC
