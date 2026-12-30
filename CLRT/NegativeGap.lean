module

public import CLRT.ComparisonInputs
public import CLRT.RealComparison
public import CLRT.InterpolationDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory Metric
namespace CLRT.Scale

variable {n : ℕ} {α ξ τ η : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- Real bound leading to `eq:tiny`. The same event covers all windows
and all nonpositive displacements on which both transfers are available. -/
theorem Vanishing.negative (hv : Vanishing n hα ξ τ μ A) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ b K F, Window n α (A j) b K F →
      ∀ w : ℝ, w ≤ 0 → |w| ≤ b → Boxes n hα ξ τ η (A j) (μ j) w →
        ‖continued n (A j) (μ j) F w‖ ≤ Real.exp (-(η/2)*(A j)^2) := by
  filter_upwards [hv.center_gap hη,hv.growth.eventually (centers_feasible n hα)] with j hg hf
  intro b K F hF w hw hwb hb
  let X := A j^2*(1-w)
  let c := axisCut n α X
  let q := X-c
  let z := A j*Real.sqrt (-w*c)
  obtain ⟨hc,hz⟩ := hf w hw
  have he : (Complex.I * Real.sqrt (-w*c))^2 = (w:ℂ)*c := by
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt
      (mul_nonneg (neg_nonneg.mpr hw) hc.le)]
    push_cast
    ring
  rw [hF.agrees (μ j) hwb he]
  apply (mul_le_mul_iff_right₀ (N_pos (0 : Fin (n+2)) (hv.positive j) (μ j))).mp
  conv_lhs =>
    lhs
    rw [← Real.norm_of_nonneg (N_pos (0 : Fin (n+2)) (hv.positive j) (μ j)).le,
      ← Complex.norm_real]
  rw [← norm_mul, real_comparison n (μ j) (hv.positive j) hw hc
    (X := X) (q := q) (z := z) rfl rfl rfl hz,Complex.norm_real,Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨hg _ _ hb.1,hg _ _ hb.2⟩


/-- `eq:interp` with the reflected interval, giving the precise
exponential constant 2η/9 of `eq:tiny`. -/
theorem comparison_interp {r a : ℝ} (hr : 0 < r) (hη : 0 < η)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200*r)))
    (hs : ∀ t ∈ Icc r (2*r), ‖f (-t)‖ ≤ Real.exp (-(η/2)*a^2))
    (hb : ∀ w ∈ closedBall (0:ℂ) (200*r), ‖f w‖ ≤ Real.exp ((η/8)*a^2))
    (w : ℂ) (hw : ‖w‖ ≤ r) :
    ‖f w‖ ≤ Real.exp (-(2*η/9)*a^2) := by
  have hm : Real.exp (-(η/2)*a^2) ≤ Real.exp ((η/8)*a^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have h := disk_interp_neg hr (Real.exp_pos _) hm f hd hs hb w hw
  apply le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (Real.exp_pos _).le
  refine h.trans_eq ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

end CLRT.Scale
