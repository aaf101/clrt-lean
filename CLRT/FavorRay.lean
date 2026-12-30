module

public import CLRT.FavorRemainder
public import CLRT.ReserveLikelihoodTilt
public import CLRT.PolarChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Conditional angular integration at a shifted Gaussian mean. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}
open Conditional

def ray (F : (Fin (n+2) → ℝ) → ℝ) (b : ℝ) (u : Fin (n+2) → ℝ) (t : ℝ) :=
  ∫ v, F (t • v) * exp (b*t*colDot v u) ∂directions (n+2)

theorem ray_measurable {F : (Fin (n+2) → ℝ) → ℝ} (hm : Measurable F)
    (b : ℝ) (u : Fin (n+2) → ℝ) : Measurable (ray F b u) := by
  have he : Measurable (fun p : ℝ × (Fin (n+2) → ℝ) =>
      F (p.1 • p.2) * exp (b*p.1*colDot p.2 u)) := by unfold colDot; fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable

theorem ray_mass (hu : colSq u = 1) (b t : ℝ) :
    (∫ v, exp (b*t*colDot v u) ∂directions (n+2)) = radialWeight n (b*t) := by
  rw [radialWeight,← mul_one ((b*t)^2),← hu,← colSq_smul,← direction_average]
  refine integral_congr_ae (ae_of_all _ fun v => congrArg exp ?_)
  simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ray_integral (hu : colSq u = 1) (b : ℝ) {F : (Fin (n+2) → ℝ) → ℝ}
    (hm : Measurable F)
    (hi : Integrable (fun T => F T * exp (colDot (b • u) T)) (gaussian 0)) :
    let G := fun T => ray F b u (√(colSq T)) / radialWeight n (b*√(colSq T))
    Integrable G (gaussian (b•u)) ∧ (∫ T, G T ∂gaussian (b•u)) = ∫ T, F T ∂gaussian (b•u) := by
  let f := fun T => F T * exp (colDot (b • u) T)
  have hf : Measurable f := by unfold f colDot; fun_prop
  have he := Polar.gaussian_law (0:Fin (n+2))
  change Integrable f _ at hi
  rw [←he] at hi
  have hj := hi.comp_measurable Polar.compose_measurable
  have hx (p : (Fin (n+2) → ℝ) × ℝ) :
      colDot (b • u) (Polar.compose p) = b*√p.2*colDot p.1 u := by
    simp only [Polar.compose,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hq : Measurable (colSq (ι:=Fin (n+2))) := by unfold colSq; fun_prop
  have eq (q : ℝ) : (∫ v, (f ∘ Polar.compose) (v,q) ∂directions (n+2)) =
      ray F b u (√q) := by simp only [f,Function.comp_apply,hx]; rfl
  have hr := hj.integral_prod_right
  simp only [eq] at hr
  have hh := Reserve.tilted_radius hu b (ray_measurable hm b u) (hr.comp_measurable hq)
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [column_tilt _ hm,colSq_smul,hu,mul_one]
  congr 1
  change (∫ T, (fun q => ray F b u (√q)) (colSq T) ∂gaussian 0) = ∫ T, f T ∂gaussian 0
  have hmq : Measurable (fun q : ℝ => ray F b u (√q)) := (ray_measurable hm b u).comp measurable_id.sqrt
  rw [← integral_map_of_stronglyMeasurable hq hmq.stronglyMeasurable]
  conv => rhs; rw [← he,
      integral_map_of_stronglyMeasurable Polar.compose_measurable hf.stronglyMeasurable]
  exact ((integral_prod_symm _ hj).trans (integral_congr_ae (ae_of_all _ eq))).symm

def scaledGain (n : ℕ) (α ε L a : ℝ) (u : Fin (n+2) → ℝ) (T : Fin (n+2) → ℝ) :=
  exp (a^2/2) * cGain n α (g n) ε L a u T

def favorAverage (n : ℕ) (α ε L a b : ℝ) (u : Fin (n+2) → ℝ) (t : ℝ) :=
  ray (scaledGain n α ε L a u) b u t / radialWeight n (b*t)

private theorem scaled_gain_bound (T : Fin (n+2) → ℝ) :
    ‖scaledGain n α ε L a u T‖ ≤ exp (a^2/2) := by
  rw [scaledGain,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_of_le_one_right (exp_pos _).le
  unfold cGain
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by simp)
  exact ae_of_all _ fun S => by rw [Real.norm_eq_abs]; exact change_abs _ _ _ _ _ _


theorem average_integral (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b ε L : ℝ) :
    let G := fun T => favorAverage n α ε L a b u (√(colSq T))
    Integrable G (gaussian (b•u)) ∧ (∫ T, G T ∂gaussian (b•u)) =
      exp (a^2/2) * Rates.gain (columnsLaw (a • u) (b • u))
        (dirRule n hα (g n) (g_measurable n) ε L) (clrtLevel n hα).1 := by
  have hm : Measurable (scaledGain n α ε L a u) :=
    measurable_const.mul (cGain_favor_measurable n hα ε L a u)
  have hi := (integrable_exp_dot (b • u)).bdd_mul hm.aestronglyMeasurable
    (c:=exp (a^2/2)) (ae_of_all _ fun T => scaled_gain_bound T)
  have h := ray_integral hu b hm hi
  refine ⟨h.1,h.2.trans ?_⟩
  unfold scaledGain
  rw [integral_const_mul,cGain_integral n hα (g_measurable n)]


theorem average_zero (ht : t ∈ Ico (0:ℝ) L) :
    favorAverage n α ε L a b u t = 0 := by
  have h : ray (scaledGain n α ε L a u) b u t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    have ht' : ¬ L ≤ √(colSq (t • v)) := by
      rw [colSq_smul,hv,mul_one,sqrt_sq ht.1]
      exact not_le.mpr ht.2
    simp [scaledGain,cGain,change,ht']
  rw [favorAverage,h,zero_div]

private theorem ray_integrable (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b t ε L : ℝ) :
    Integrable (fun v => exp (b*t*colDot v u)) (directions (n+2)) ∧
    Integrable (fun v => scaledGain n α ε L a u (t • v) * exp (b*t*colDot v u)) (directions (n+2)) := by
  have hm : Measurable (scaledGain n α ε L a u) :=
    measurable_const.mul (cGain_favor_measurable n hα ε L a u)
  have hi : Integrable (fun v => exp (b*t*colDot v u)) (directions (n+2)) := by
    by_contra h
    have hr := ray_mass hu b t
    rw [integral_undef h] at hr
    exact (radialWeight_pos n _).ne hr
  have hmt : Measurable (fun v : Fin (n+2) → ℝ => scaledGain n α ε L a u (t • v)) := by
    apply hm.comp
    fun_prop
  refine ⟨hi,hi.bdd_mul (c:=exp (a^2/2)) hmt.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun v => scaled_gain_bound (t • v)

theorem average_crude (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1)
    (he : ChangeEstimate n hα (g n) ε L C) (ht : L ≤ t) (ha : 0 ≤ a) (b : ℝ) :
    -(C*ε*a^2*exp (C*a)) ≤ favorAverage n α ε L a b u t := by
  obtain ⟨hi,hj⟩ := ray_integrable hα hu a b t ε L
  rw [favorAverage,le_div_iff₀ (radialWeight_pos n _),←ray_mass hu b t,← integral_const_mul]
  unfold ray
  refine integral_mono_ae (hi.const_mul (-(C*ε*a^2*exp (C*a)))) hj ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  exact mul_le_mul_of_nonneg_right (abs_le.mp (he.crude t ht v u hv hu a ha)).1 (exp_pos _).le

end CLRT.Favor
