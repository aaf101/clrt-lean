module

public import CLRT.EllipsoidReal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
open scoped ComplexConjugate
namespace CLRT

/-- The rotated ellipsoid equation in `lem:exact`. Here z is a square root
of c and b is a square root of the moving center for X. The variable h
is the *logarithmic* displacement of X. -/
def residual (n : ℕ) (α : ℝ) (z b h : ℂ) : ℂ :=
  ellipsoid n (z,b * Complex.exp (h/2)) - (1 - α)

private theorem ellipsoid_conj (n : ℕ) (z w : ℂ) :
    ellipsoid n (conj z, conj w) = conj (ellipsoid n (z,w)) := by
  simp only [ellipsoid, map_mul, map_pow, ← integral_conj]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro d
  simp [← Complex.exp_conj, map_ofNat]

theorem residual_conj (n : ℕ) (α : ℝ) (z b : ℝ) (h : ℂ) :
    residual n α z b (conj h) = conj (residual n α z b h) := by
  simp only [residual, map_sub, map_one, Complex.conj_ofReal, ← ellipsoid_conj, map_mul,
    ← Complex.exp_conj, map_div₀, map_ofNat]


private theorem residual_deriv (n : ℕ) (α : ℝ) (z b h : ℂ) :
    HasDerivAt (residual n α z b)
      (deriv (fun w => ellipsoid n (z,w)) (b * Complex.exp (h/2)) *
        (b * (Complex.exp (h/2) * (1/2)))) h := by
  have hd : DifferentiableAt ℂ (fun w => ellipsoid n (z,w)) (b * Complex.exp (h/2)) :=
    (ellipsoid_analytic n _).differentiableAt.comp _ (differentiableAt_const z |>.prodMk
      differentiableAt_id)
  exact (hd.hasDerivAt.comp h (((hasDerivAt_id' h).div_const 2).cexp.const_mul b)).sub_const _

theorem residual_differentiable (n : ℕ) (α : ℝ) (z b : ℂ) :
    Differentiable ℂ (residual n α z b) := fun h => (residual_deriv n α z b h).differentiableAt

theorem regular_of_residual (n : ℕ) {α : ℝ} {z b h : ℂ}
    (hd : deriv (residual n α z b) h ≠ 0) :
    deriv (fun w => ellipsoid n (z,w)) (b * Complex.exp (h/2)) ≠ 0 := by
  rw [(residual_deriv n α z b h).deriv] at hd
  exact left_ne_zero_of_mul hd


/-- Estimates on a *trial* arc, sufficient for continuation in
`lem:exact`. Neither an exact zero nor a continuation is assumed. -/
structure TrialArc (n : ℕ) (α r R : ℝ) where
  z : unitInterval → ℂ
  b : unitInterval → ℂ
  a : unitInterval → ℂ
  cz : Continuous z
  cb : Continuous b
  ca : Continuous a
  start : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ z 0 = x ∧ b 0 = y
  stop : z 1 = R * Complex.I
  ne : ∀ t, a t ≠ 0
  initial : ∀ t, ‖residual n α (z t) (b t) 0 / a t‖ ≤ r / 4
  linear : ∀ t, ∀ h ∈ closedBall (0:ℂ) r,
    ‖deriv (residual n α (z t) (b t)) h / a t - 1‖ ≤ 1 / 2

/-- The large arcs and endpoint estimates of `lem:exact`, in square-root
coordinates. Only the approximate centers enter the bounds. -/
def TrialArcs (n : ℕ) (α : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ R : ℕ → ℝ, ∃ A : ∀ j, TrialArc n α r (R j),
    Filter.Tendsto R Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun j => ‖(A j).b 1‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun j => R j * ‖(A j).b 1‖) Filter.atTop (nhds 0)

end CLRT
