module

public import CLRT.SectorBasic
public import CLRT.ArcCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory
namespace CLRT.Sector

/-- Displacement of the positive radial center. -/
def axis (y : ℝ) (h : ℂ) : ℂ := y * Complex.exp (h/2)

private theorem axis_bound {y Y : ℝ} (hy : y ∈ Ioc 0 Y) {h : ℂ}
    (hh : h ∈ closedBall (0:ℂ) 1) :
    ‖axis y h‖ ≤ y * Real.exp 1 := by
  rw [axis,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ hy.1.le
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith [mem_closedBall_zero_iff.mp hh]

/-- The model value expressed in unrotated radial coordinates. -/
private theorem model_eq (n : ℕ) (α y L : ℝ)
    (he : radialCDF n y + (L:ℂ) * (y:ℂ)^(n+1) = ↑(1-α)) (h : ℂ) :
    arcModel n α y h = radialCDF n (axis y h) + L * (axis y h)^(n+1) - (1-α) := by
  rw [Complex.ofReal_sub,Complex.ofReal_one] at he
  have he' : 1 - (α:ℂ) - radialCDF n y = L * (y:ℂ)^(n+1) := by rw [← he]; ring
  rw [arcModel,he',axis,mul_pow,← Complex.exp_natCast_mul]
  push_cast
  rw [show ((n:ℂ)+1)/2*h = ((n:ℂ)+1)*(h/2) by ring]
  ring


theorem radial_uniform (n : ℕ) (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ Ioc 0 Y, ∀ r : ℂ, ‖r‖ = 1 → ‖r-1‖*y ≤ η →
      ∀ h ∈ closedBall (0:ℂ) 1, ‖radialCDF n (r * axis y h) - radialCDF n (axis y h)‖ ≤ δ := by
  have hd : Continuous (radialCDF n) := continuous_iff_continuousAt.mpr
    (fun x => (radialCDF_analytic n x).continuousAt)
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) (Y * Real.exp 1)).uniformContinuousOn_of_continuous
      hd.continuousOn) δ hδ
  refine ⟨ε/2 / Real.exp 1,by positivity,?_⟩
  intro y hy r hr hr' w hw
  have ha := axis_bound hy hw
  have hu : ‖axis y w‖ ≤ Y * Real.exp 1 :=
    ha.trans (mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos _).le)
  have hl : dist (r * axis y w) (axis y w) < ε := by
    rw [dist_eq_norm,← sub_one_mul,norm_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    rw [← mul_assoc]
    exact ((le_div_iff₀ (Real.exp_pos _)).mp hr').trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (h _ (mem_closedBall_zero_iff.mpr (by rw [norm_mul,hr,one_mul]; exact hu))
    _ (mem_closedBall_zero_iff.mpr hu) hl).le


def budget (n : ℕ) (Y : ℝ) := (Y^(n+1)+1) * (Real.exp 1)^(n+1)

/-- `eq:continuation-sectors`. Multiplication by the radial power controls
the remainder uniformly even where the endpoint term grows. -/
theorem pointwise (n : ℕ) {α Y L y ε δ : ℝ} {r l z : ℂ}
    (hy : y ∈ Ioc 0 Y) (hr : ‖r‖ = 1) (hl : ‖l‖ = L)
    (he : radialCDF n y + (L:ℂ) * (y:ℂ)^(n+1) = ↑(1-α))
    (hb : y^(n+1) * (1 + L) ≤ Y^(n+1) + 1)
    (hε : 0 < ε) (hp : ‖l*r^(n+1) - L‖ ≤ ε)
    (hs : ∀ w : ℂ, ‖w‖ ≤ Y * Real.exp 1 →
      ‖ellipsoid n (z,w) - radialCDF n w - l * w^(n+1)‖ ≤ ε * ((1 + ‖l‖) * ‖w‖^(n+1)))
    {h : ℂ} (hh : h ∈ closedBall (0:ℂ) 1)
    (hd : ‖radialCDF n (r * axis y h) - radialCDF n (axis y h)‖ ≤ δ) :
    ‖residual n α z (r*y) h - arcModel n α y h‖ ≤
      ε * budget n Y + δ + ε * budget n Y := by
  let v := axis y h
  have hv : ‖v‖ ≤ y * Real.exp 1 := axis_bound hy hh
  have hu : ‖r*v‖ ≤ Y * Real.exp 1 := by
    rw [norm_mul,hr,one_mul]
    exact hv.trans (mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos _).le)
  have ha : (1 + ‖l‖) * ‖v‖^(n+1) ≤ budget n Y := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg v) hv (n+1)) (by positivity))
    rw [mul_pow,← mul_assoc,hl,mul_comm (1+L)]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have ha' : ‖v‖^(n+1) ≤ budget n Y :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))).trans ha
  have h₁ := hs _ hu
  rw [norm_mul,hr,one_mul] at h₁
  have h₂ : ‖(l*r^(n+1) - L) * v^(n+1)‖ ≤ ε * budget n Y := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul hp ha' (by positivity) hε.le
  rw [residual,model_eq n α y L he,mul_assoc]
  change ‖ellipsoid n (z,r*v) - (1-α) - (radialCDF n v + L * v^(n+1) - (1-α))‖ ≤ _
  rw [show ellipsoid n (z,r*v) - (1-α) - (radialCDF n v + L * v^(n+1) - (1-α)) =
    (ellipsoid n (z,r*v) - radialCDF n (r*v) - l * (r*v)^(n+1)) +
    (radialCDF n (r*v) - radialCDF n v) + (l*r^(n+1) - L) * v^(n+1) by rw [mul_pow]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left ha hε.le)) hd)) h₂)

end CLRT.Sector
