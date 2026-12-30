module

public import CLRT.SpectralGapDef
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Weighted comparison by completion of squares

Integrating the derivative of the boundary term gives a Rayleigh
inequality for each vertical slice of the limiting transform. Only the
positivity and differential inequality of the comparison function are
used. In particular no spectral decomposition is required.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.Scale

private def rho (x : ℝ) := Real.exp (-(x^2)/2)

private theorem deriv_rho (x : ℝ) : HasDerivAt rho (-x*rho x) x := by
  have h := (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp
  convert h using 1
  · rfl
  unfold rho
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

private def flux (g h v : ℝ → ℝ) (x : ℝ) := rho x * (g x)^2 * v x / h x

private def slope (g h v j : ℝ → ℝ) (x : ℝ) :=
  (((-x*rho x*(g x)^2 + rho x*(2*g x*deriv g x))*v x + rho x * (g x)^2 * j x)*h x -
    rho x * (g x)^2 * v x * v x) / (h x)^2

private theorem deriv_flux {g h v j : ℝ → ℝ} {x : ℝ} (hg : ContDiff ℝ 1 g)
    (hh : HasDerivAt h (v x) x) (hv : HasDerivAt v (j x) x) (hp : 0 < h x) :
    HasDerivAt (flux g h v) (slope g h v j x) x := by
  have h' := (((deriv_rho x).mul (((hg.differentiable one_ne_zero) x).hasDerivAt.pow 2)).mul
    hv).fun_div hh hp.ne'
  convert h' using 1
  · rfl
  unfold slope
  simp


private theorem square_bound {M x h v j g p w : ℝ} (hp : 0 < h) (hw : 0 < w)
    (hs : (M-1)*h ≤ x*v-j) :
    (((-x*w*g^2+w*(2*g*p))*v+w*g^2*j)*h - w*g^2*v*v)/h^2 ≤
      w*p^2-(M-1)*(w*g^2) := by
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hw.le (sq_nonneg g)) hp.le) (sub_nonneg.mpr hs)
  have h₂ := mul_nonneg hw.le (sq_nonneg (h*p-v*g))
  linarith only [h₁,h₂]

private theorem slope_integrable {a b : ℝ} {g h v j : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContDiff ℝ 1 g) (hh : Continuous h) (hv : Continuous v) (hj : Continuous j)
    (hp : ∀ x ∈ Icc a b, 0 < h x) :
    IntervalIntegrable (slope g h v j) volume a b := by
  have hg₀ := hg.continuous
  have hg₁ := hg.continuous_deriv le_rfl
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold slope rho
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun x hx => pow_ne_zero _ (hp x hx).ne')


theorem gap_integrable (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => Real.exp (-(x^2)/2)*(g x)^2) volume a b :=
  (show Continuous (fun x => Real.exp (-(x^2)/2)*(g x)^2) by fun_prop).intervalIntegrable _ _

/-- Picone's inequality for the Gaussian weight in `eq:profile`.
At a left Neumann boundary the derivative of h vanishes. At an interior
zero of g the boundary term vanishes regardless of the choice of h. -/
theorem gap_from_supersolution {M a b : ℝ} {g h v j : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContDiff ℝ 1 g) (ha : g a = 0 ∨ v a = 0) (hb : g b = 0)
    (hh : ∀ x, HasDerivAt h (v x) x) (hv : ∀ x, HasDerivAt v (j x) x) (hj : Continuous j)
    (hs : ∀ x ∈ Icc a b, 0 < h x ∧ (M-1)*h x ≤ x*v x-j x) :
    gapInequality M g a b := by
  have hi := slope_integrable hab hg
    (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt) hj (fun x hx => (hs x hx).1)
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (flux g h v) (slope g h v j x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx => deriv_flux hg (hh x) (hv x) (hs x hx).1
  have he : (∫ x in a..b, slope g h v j x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    rcases ha with ha|ha <;> simp [flux,hb,ha]
  have h₁ := gap_integrable _ (hg.continuous_deriv le_rfl) a b
  have h₂ := (gap_integrable _ hg.continuous a b).const_mul (M-1)
  have hm := intervalIntegral.integral_mono_on hab hi (h₁.sub h₂)
    (fun x hx => square_bound (hs x hx).1 (Real.exp_pos _) (hs x hx).2)
  rw [he,intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul] at hm
  exact sub_nonneg.mp hm

/-- Combining two adjacent variational estimates in `eq:profile`. -/
theorem gapInequality.join {M a b c : ℝ} {g : ℝ → ℝ} (hab : gapInequality M g a b)
    (hbc : gapInequality M g b c) (hg : ContDiff ℝ 1 g) : gapInequality M g a c := by
  unfold gapInequality
  have hd := hg.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (gap_integrable _ hg.continuous a b) (gap_integrable _ hg.continuous b c),
      ← intervalIntegral.integral_add_adjacent_intervals
        (gap_integrable _ hd a b) (gap_integrable _ hd b c),mul_add]
  exact add_le_add hab hbc

end CLRT.Scale

