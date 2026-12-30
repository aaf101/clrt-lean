module

public import CLRT.AnnulusProfileCost
public import CLRT.AnnulusHeatSigned
public import CLRT.AnnulusCriticalCoefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact affine contribution of the quadratic test weight in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

open Conditional (gaussian)
variable {f g : ℝ → ℝ} {t c d w : ℝ} {n : ℕ}

def contrastQ (n : ℕ) (f : ℝ → ℝ) (t c w : ℝ) :=
  ∫ Z : Fin (n+2) → ℝ,
    kernelQ f (c*(1-t^2*w/(t^2+c))) (t^2*w) (shifted t Z) -
      kernelQ f c 0 (shifted t Z) ∂gaussian 0

private theorem kernel_affine (f : ℝ → ℝ) (t c w : ℝ) (V : Fin (n+2) → ℝ) :
    kernelQ f (c*(1-t^2*w/(t^2+c))) (t^2*w) V - kernelQ f c 0 V =
      (t^2*w) * (f (strength V) * V 1^2 - c/(t^2+c) * (f (strength V)*V 0^2)) := by
  unfold kernelQ
  ring


/-- The coefficient of w in `sec:rapid` before clipping, for a general signed
compactly supported weight, using the Gaussian Hessian identities. -/
theorem contrastQ_signed (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g)
    (ht : 0 < t) (c w : ℝ) :
    contrastQ n (f-g) t c w = w * quadraticCoeff (heat n (f-g)) t c := by
  obtain ⟨h₀,e₀⟩ := heat_parallel_sub n hf hg ht
  obtain ⟨h₁,e₁⟩ := heat_perp_sub n hf hg ht
  unfold contrastQ quadraticCoeff
  simp only [kernel_affine]
  rw [integral_const_mul, integral_sub h₁ (h₀.const_mul _),integral_const_mul,e₁,e₀]
  ring


theorem contrastQ_weight (n : ℕ) (hf : RadialWeight f) (ht : 0 < t) (c w : ℝ) :
    contrastQ n f t c w = w * quadraticCoeff (heat n f) t c := by
  have h₀ : RadialWeight (0 : ℝ → ℝ) :=
    ⟨measurable_const,fun _ _ => le_rfl,⟨0,fun _ _ => le_rfl⟩,0,fun _ _ => rfl⟩
  simpa only [sub_zero] using contrastQ_signed n hf h₀ ht c w

theorem contrastQ_decompose (n : ℕ) (hf : RadialWeight f) (ht : 0 < t)
    (hc : 0 ≤ c) (hw : w ∈ Icc (0:ℝ) 1) :
    reduced (n := n) (quadratic f) t (c*(1-t^2*w/(t^2+c))) (t^2*w) -
      reduced (n := n) (quadratic f) t c 0 = contrastQ n f t c w := by
  have hy : 0 ≤ c*(1-t^2*w/(t^2+c)) := by
    refine mul_nonneg hc (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_))
    exact (mul_le_of_le_one_right (sq_nonneg _) hw.2).trans (le_add_of_nonneg_right hc)
  obtain ⟨i₁,e₁⟩ := formula_Q (n := n) hf t hy (mul_nonneg (sq_nonneg _) hw.1)
  obtain ⟨i₀,e₀⟩ := formula_Q (n := n) hf t hc le_rfl
  rw [e₁,e₀,contrastQ,integral_sub i₁ i₀]


/-- On the actual CLRT boundary the quadratic reference difference in
`sec:rapid` is linear in w = d/t², including the two endpoints. -/
theorem quadratic_affine (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hf : RadialWeight f)
    (ht : 0 < t) (hw : w ∈ Icc (0:ℝ) 1) :
    let c := knownCritical n α (t^2)
    reduced (n := n) (quadratic f) t (Rates.boundary (knownCritical n α) (t^2) (t^2*w)) (t^2*w) -
      reduced (n := n) (quadratic f) t c 0 = w * quadraticCoeff (heat n f) t c := by
  intro c
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα _
  exact (contrastQ_decompose n hf ht hc.le hw).trans (contrastQ_weight n hf ht c w)

theorem contrastQ_tapered {A : ℕ → ℝ → ℝ} (h : ∀ i ≤ J, Continuous (A i)) (M n : ℕ)
    (hB : 0 < B) (ht : 0 < t) (c w : ℝ) :
    contrastQ n (tapered J M A B) t c w = w * quadraticCoeff (heat n (tapered J M A B)) t c := by
  let f := tapered J M A B
  have h₁ := tapered_radial h M hB
  have h₂ : RadialWeight (fun r => max (-f r) 0) := by
    apply positive_radial ((taper_smooth _).continuous.mul (assembled_continuous h B)).neg
      (R := 2*B^M)
    intro r hr
    change -tapered J M A B r = 0
    rw [tapered_zero _ _ _ hB hr.le,neg_zero]
  have he : (fun r => max (f r) 0) - (fun r => max (-f r) 0) = f := by
    funext r
    simp only [Pi.sub_apply]
    rcases le_total (f r) 0 with hh|hh
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]; ring
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
  have hs := contrastQ_signed n h₁ h₂ ht c w
  rw [show _ = f from he] at hs
  exact hs

end CLRT.Annulus

