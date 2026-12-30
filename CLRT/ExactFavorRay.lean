module

public import CLRT.ExactFavorRemainder
public import CLRT.FavorRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional radial representation for the printed fields in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

open Conditional


def exact_scaledGain (n : ℕ) (α ε L a : ℝ) (u : Fin (n+2) → ℝ) (T : Fin (n+2) → ℝ) :=
  exp (a^2/2) * cGain n α (G n) ε L a u T


def exact_favorAverage (n : ℕ) (α ε L a b : ℝ) (u : Fin (n+2) → ℝ) (t : ℝ) :=
  ray (exact_scaledGain n α ε L a u) b u t / radialWeight n (b*t)


private theorem exact_scaled_gain_bound (T : Fin (n+2) → ℝ) :
    ‖exact_scaledGain n α ε L a u T‖ ≤ exp (a^2/2) := by
  rw [exact_scaledGain,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_of_le_one_right (exp_pos _).le
  unfold cGain
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by simp)
  exact ae_of_all _ fun S => by rw [Real.norm_eq_abs]; exact change_abs _ _ _ _ _ _



theorem exact_average_integral (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b ε L : ℝ) :
    let G := fun T => exact_favorAverage n α ε L a b u (√(colSq T))
    Integrable G (gaussian (b•u)) ∧ (∫ T, G T ∂gaussian (b•u)) =
      exp (a^2/2) * Rates.gain (columnsLaw (a • u) (b • u))
        (dirRule n hα (ExactFavor.G n) (G_measurable n) ε L) (clrtLevel n hα).1 := by
  have hm : Measurable (exact_scaledGain n α ε L a u) :=
    measurable_const.mul (exact_cGain_favor_measurable n hα ε L a u)
  have hi := (integrable_exp_dot (b • u)).bdd_mul hm.aestronglyMeasurable
    (c:=exp (a^2/2)) (ae_of_all _ fun T => exact_scaled_gain_bound T)
  have h := ray_integral hu b hm hi
  refine ⟨h.1,h.2.trans ?_⟩
  unfold exact_scaledGain
  rw [integral_const_mul,cGain_integral n hα (G_measurable n)]



theorem exact_average_zero (ht : t ∈ Ico (0:ℝ) L) :
    exact_favorAverage n α ε L a b u t = 0 := by
  have h : ray (exact_scaledGain n α ε L a u) b u t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    have ht' : ¬ L ≤ √(colSq (t • v)) := by
      rw [colSq_smul,hv,mul_one,sqrt_sq ht.1]
      exact not_le.mpr ht.2
    simp [exact_scaledGain,cGain,change,ht']
  rw [exact_favorAverage,h,zero_div]


private theorem exact_ray_integrable (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b t ε L : ℝ) :
    Integrable (fun v => exp (b*t*colDot v u)) (directions (n+2)) ∧
    Integrable (fun v => exact_scaledGain n α ε L a u (t • v) * exp (b*t*colDot v u)) (directions (n+2)) := by
  have hm : Measurable (exact_scaledGain n α ε L a u) :=
    measurable_const.mul (exact_cGain_favor_measurable n hα ε L a u)
  have hi : Integrable (fun v => exp (b*t*colDot v u)) (directions (n+2)) := by
    by_contra h
    have hr := ray_mass hu b t
    rw [integral_undef h] at hr
    exact (radialWeight_pos n _).ne hr
  have hmt : Measurable (fun v : Fin (n+2) → ℝ => exact_scaledGain n α ε L a u (t • v)) := by
    apply hm.comp
    fun_prop
  refine ⟨hi,hi.bdd_mul (c:=exp (a^2/2)) hmt.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun v => exact_scaled_gain_bound (t • v)


theorem exact_average_crude (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1)
    (he : ChangeEstimate n hα (G n) ε L C) (ht : L ≤ t) (ha : 0 ≤ a) (b : ℝ) :
    -(C*ε*a^2*exp (C*a)) ≤ exact_favorAverage n α ε L a b u t := by
  obtain ⟨hi,hj⟩ := exact_ray_integrable hα hu a b t ε L
  rw [exact_favorAverage,le_div_iff₀ (radialWeight_pos n _),←ray_mass hu b t,← integral_const_mul]
  unfold ray
  refine integral_mono_ae (hi.const_mul (-(C*ε*a^2*exp (C*a)))) hj ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  exact mul_le_mul_of_nonneg_right (abs_le.mp (he.crude t ht v u hv hu a ha)).1 (exp_pos _).le


end CLRT.ExactFavor

