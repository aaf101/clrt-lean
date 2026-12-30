module

public import CLRT.SectorError
public import CLRT.SectorWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Real
namespace CLRT.Sector

def turn (t : unitInterval) := π * t.val - π/2

private theorem turn_mem (t : unitInterval) : turn t ∈ Icc (-(π/2)) (π/2) := by
  have h := mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le
  have h' := mul_nonneg Real.pi_pos.le t.property.1
  unfold turn
  constructor <;> linarith

theorem shift_error (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc (-(π/2)) (π/2),
      ‖wave n R u * rotate n R u ^ (n+1) - amp n R u‖ ≤ ε := by
  filter_upwards [amp_left n (half_pos hε),eventually_gt_atTop 0] with R h hR
  intro u hu
  rcases le_total 0 u with h₁|h₁
  · rw [rotate_cancel n R h₁,sub_self,norm_zero]
    exact hε.le
  rw [rotate_left n R h₁,one_pow,mul_one]
  apply (norm_sub_le _ _).trans
  rw [wave_norm n hR,Complex.norm_real, Real.norm_eq_abs,abs_of_pos (amp_pos n hR u)]
  linarith [h u ⟨hu.1,h₁⟩]


/-- The semicircle, together with the moving center in displacement
coordinates, supplies an approximate arc as soon as the analytic error
and the size of the endpoint meet their bounds. -/
theorem make_arc (n : ℕ) {α Y R L δ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α)
    (hR : 0 < R)
    (ha : ∀ u ∈ Icc (-(π/2)) (π/2), ∀ h ∈ closedBall (0:ℂ) 1,
      ‖residual n α (point R u) (rotate n R u * arcCenter n α (amp n R u)) h -
        arcModel n α (arcCenter n α (amp n R u)) h‖ ≤ δ)
    (hf : R * arcCenter n α (amp n R (π/2)) ≤ 1/L) :
    ∃ A : ApproxArc n α (fun y : Icc (0:ℝ) Y => arcModel n α y) 1 δ R,
      R * ‖A.b 1‖ ≤ 1/L := by
  let y (t : unitInterval) := arcCenter n α (amp n R (turn t))
  have hy (t) : y t ∈ Ioc 0 Y := (arcCenter_spec n hα hY he (amp_pos n hR _).le).1
  have h0 : turn 0 = -(π/2) := by simp [turn]
  have h1 : turn 1 = π/2 := by simp [turn]; ring
  have ht : Continuous turn := by unfold turn; fun_prop
  have hc : Continuous y := (arcCenter_continuous_global n hα).comp
    (show Continuous (fun t => amp n R (turn t)) by unfold amp; fun_prop)
  refine ⟨⟨fun t => point R (turn t), fun t => rotate n R (turn t) * y t,
    fun t => ⟨y t,(hy t).1.le,(hy t).2⟩, ?_,?_,hc.subtype_mk _,?_,?_,
    fun t => ha _ (turn_mem t)⟩,?_⟩
  · unfold point
    fun_prop
  · have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    unfold rotate phase
    fun_prop
  · exact ⟨R,y 0,hR,(hy 0).1,by rw [h0,point_start],
      by rw [h0,rotate_left n R (by linarith [Real.pi_pos] : -(π/2) ≤ 0),one_mul]⟩
  · rw [h1,point_end]
  · change R * ‖rotate n R (turn 1) * y 1‖ ≤ _
    rw [norm_mul,rotate_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hy 1).1]
    unfold y
    rw [h1]
    exact hf

end CLRT.Sector
