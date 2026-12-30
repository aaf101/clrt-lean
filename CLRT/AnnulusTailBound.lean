module
public import CLRT.AnnulusTailMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


theorem noise_radial (hW : RadialWeight W) (m : ℕ) {T U : Fin k → ℝ}
    (ht : colSq T = colSq U) : noise W m T = noise W m U := by
  obtain ⟨H,hH⟩ := rotate_exists T U ht
  have hr (v : Fin k → ℝ) : colSq (rotate H v) = colSq v := by
    rw [←norm_sq_col,←norm_sq_col,rotate,toLp_ofLp,H.norm_map]
  have hm : Measurable (fun z => radial W m (U+z) * exp (colSq z/8)) := by
    have := radial_meas k hW m
    unfold colSq
    fun_prop
  have he := integral_map_of_stronglyMeasurable (μ := gaussian 0) (rotate_measurable H)
    hm.stronglyMeasurable
  rw [rotate_gaussian] at he
  simp only [←hH,←rotate_add,radial,strength,hr] at he
  rw [←hH]
  exact he.symm

theorem lower_noise (T Z : Fin k → ℝ) :
    (strength T-strength (T+Z))^2 ≤ colSq Z := by
  have h (v : Fin k → ℝ) : ‖(toLp 2 v : Vec k)‖ = strength v := by
    rw [strength,← norm_sq_col,sqrt_sq (norm_nonneg _)]
  have ht := abs_norm_sub_norm_le (toLp 2 T : Vec k) (toLp 2 (T+Z) : Vec k)
  rw [h,h,show (toLp 2 (T+Z) : Vec k) = toLp 2 T + toLp 2 Z from rfl,sub_add_cancel_left,
    norm_neg,h] at ht
  rw [←strength_sq,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ht 2

theorem average_bound (h : Envelope K A W m) (S T : Fin (n+2) → ℝ)
    {s : ℝ} (hd : ∀ r, 0 ≤ r → W r ≠ 0 → δ ≤ s + (strength T-r)^2) :
    |average K (S,T)| ≤ A * exp (colSq S/4) * exp ((s-δ)/8) * noise W m T := by
  have ha := h.pos
  rw [←Real.norm_eq_abs,average,noise,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  have h₁ := (noise_sliced h.weight m T).const_mul (A * exp (colSq S/4) * exp ((s-δ)/8))
  have h₂ (Z : Fin (n+2) → ℝ) : ‖K (S,T+Z)‖ ≤
      A * exp (colSq S/4) * exp ((s-δ)/8) * (radial W m (T+Z) * exp (colSq Z/8)) := by
    apply (h.bound _ _).trans
    by_cases h₃ : W (strength (T+Z)) = 0
    · simp [radial,h₃]
    have ht := hd (strength (T+Z)) (sqrt_nonneg _) h₃
    rw [show A * exp (colSq S/4) * exp ((s-δ)/8) * (radial W m (T+Z) * exp (colSq Z/8)) =
      A * exp (colSq S/4) * radial W m (T+Z) * (exp ((s-δ)/8) * exp (colSq Z/8)) by ring,
      ← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) (radial_nonneg h.weight _ _))
      (one_le_exp_iff.mpr (by linarith only [ht,lower_noise T Z]))
  have hm : Measurable (fun Z => K (S,T+Z)) :=
    h.symmetric.meas.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  exact integral_mono (h₁.mono' hm.aestronglyMeasurable (ae_of_all _ h₂)).norm h₁ h₂

def budget (n : ℕ) (α A : ℝ) :=
  A * (1 + exp (knownCritical n α 0/4))

theorem budget_pos (n : ℕ) (α : ℝ) (hA : 0 < A) : 0 < budget n α A :=
  mul_pos hA (by positivity)

theorem cost_bound (h : Envelope K A W m) (hα : α ∈ Ioo (0:ℝ) 1)
    (p : Columns (n+2)) (hd : ∀ r, 0 ≤ r → W r ≠ 0 →
      δ ≤ colSq p.1 + (strength p.2-r)^2) :
    cost K α p ≤ budget n α A * exp (-δ/8) * mass W m p := by
  let T := (Pi.single 0 (strength p.2) : Fin (n+2) → ℝ)
  let q := colSq p.2
  let S := plane n (√(knownCritical n α q)) (√0)
  have ht : colSq T = colSq p.2 := by
    simp [T,colSq,Pi.single_apply,ite_pow,show strength p.2 ^ 2 = _ from strength_sq p.2]
  have ht' : strength T = strength p.2 := congrArg Real.sqrt ht
  have hc : 0 < knownCritical n α q := cutoff_positive (n+1) hα _
  have hs : colSq S = knownCritical n α q := by
    simp only [S,plane_sq,sq_sqrt hc.le,sqrt_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  have h₁ := average_bound h p.1 p.2 hd
  have h₂ := average_bound h S T (δ := δ) (s := colSq p.1) (by rw [ht']; exact hd)
  rw [noise_radial h.weight m ht,hs] at h₂
  apply (add_le_add h₁ h₂).trans
  have hp : 0 ≤ colSq p.1 := by rw [←strength_sq]; positivity
  have ha := h.pos
  have hn := noise_nonneg h.weight m p.2
  have he : exp (knownCritical n α q / 4) ≤
      exp (knownCritical n α 0/4) * exp (colSq p.1/4) := by
    have hu : knownCritical n α q ≤ knownCritical n α 0 := cutoff_upper (n+1) hα _
    rw [← exp_add,exp_le_exp]
    linarith
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha.le) (exp_pos _).le) hn)).trans_eq ?_
  rw [mass,size,budget,show (3/4)*colSq p.1/2 = colSq p.1/4 + colSq p.1/8 by ring,
    show (colSq p.1-δ)/8 = colSq p.1/8 + -δ/8 by ring,exp_add,exp_add]
  ring

theorem cost_nonneg (K : Columns (n+2) → ℝ) (α : ℝ) (p : Columns (n+2)) :
    0 ≤ cost K α p := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem cost_integrable (h : Envelope K A W m) (hα : α ∈ Ioo (0:ℝ) 1) :
    Integrable (cost K α) (reference (n+2)) := by
  apply ((mass_int (n+2) h.weight m).1.const_mul (budget n α A * exp (-0/8))).mono'
    (cost_meas h.symmetric hα).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (cost_nonneg _ _ _)]
  exact cost_bound h hα p (fun _ _ _ => add_nonneg (by rw [←strength_sq]; positivity)
    (sq_nonneg _))

theorem cost_total (h : Envelope K A W m) (hα : α ∈ Ioo (0:ℝ) 1)
    {E : Set (Columns (n+2))} (hE : MeasurableSet E)
    (hd : ∀ p ∈ E, ∀ r, 0 ≤ r → W r ≠ 0 →
      δ ≤ colSq p.1 + (strength p.2-r)^2) :
    (∫ p in E, cost K α p ∂reference (n+2)) ≤
      budget n α A * exp (-δ/8) *
      (gaussianFactor (n+2) * ∫ T : Fin (n+2) → ℝ, radial W m T) := by
  rw [← (mass_int _ h.weight m).2,←integral_const_mul,← integral_indicator hE]
  apply integral_mono ((cost_integrable h hα).indicator hE)
    ((mass_int _ h.weight m).1.const_mul _)
  intro p
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp]
    exact cost_bound h hα p (hd _ hp)
  rw [indicator_of_notMem hp]
  exact mul_nonneg (mul_nonneg (budget_pos _ _ h.pos).le (exp_pos _).le)
    (mul_nonneg (exp_pos _).le (noise_nonneg h.weight m p.2))

theorem Q_radial (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ → ℝ, RadialWeight W →
      Integrable (cost (n := n) (quadratic W) α) (reference (n+2)) ∧
      (∫ p, cost (n := n) (quadratic W) α p ∂reference (n+2)) ≤
        C * ∫ r in Ioi (0:ℝ), W r * r^(n+3) := by
  let C := budget n α 5 * gaussianFactor (n+2) * spatialFactor n
  refine ⟨|C|+1,by positivity,?_⟩
  intro W hW
  have h := quadratic_env n hW
  refine ⟨cost_integrable h hα,?_⟩
  have hu := cost_total h hα (δ := 0) MeasurableSet.univ
    (fun p _ _ _ _ => add_nonneg (by rw [←strength_sq]; positivity) (sq_nonneg _))
  rw [setIntegral_univ,neg_zero,zero_div,exp_zero,mul_one,radial_exact] at hu
  apply hu.trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (setIntegral_nonneg measurableSet_Ioi
      (fun r hr => mul_nonneg (hW.nonneg _ (le_of_lt hr)) (pow_nonneg (le_of_lt hr) _)))

def exteriorConstant (n : ℕ) (α A : ℝ) :=
  |budget n α A * gaussianFactor (n+2) * volumeFactor (n+2)| + 1

theorem exteriorConstant_pos (n : ℕ) (α A : ℝ) : 0 < exteriorConstant n α A :=
  by unfold exteriorConstant; positivity

theorem exterior_total (h : Envelope K A W m) (hα : α ∈ Ioo (0:ℝ) 1)
    {E : Set (Columns (n+2))} (hE : MeasurableSet E)
    (hd : ∀ p ∈ E, ∀ r, 0 ≤ r → W r ≠ 0 → δ ≤ colSq p.1 + (strength p.2-r)^2)
    (hR : 0 < R) (hb : ∀ r, 0 ≤ r → W r ≤ M) (hr : ∀ r, R < r → W r = 0) :
    (∫ p in E, cost K α p ∂reference (n+2)) ≤
      exteriorConstant n α A * M * R^(n+2+m) * exp (-δ/8) := by
  apply (cost_total h hα hE hd).trans
  have hM := (h.weight.nonneg 0 le_rfl).trans (hb 0 le_rfl)
  have ht := radial_bound (n+2) h.weight m hR hb hr
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (gaussianFactor_nonneg _))
    (mul_nonneg (budget_pos _ _ h.pos).le (exp_pos _).le)).trans
  unfold exteriorConstant
  rw [show budget n α A * exp (-δ/8) *
      (gaussianFactor (n+2)*(volumeFactor (n+2)*M*R^(n+2+m))) =
      budget n α A * gaussianFactor (n+2) * volumeFactor (n+2) * M * R^(n+2+m) * exp (-δ/8)
      by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hM)
    (pow_nonneg hR.le _)) (exp_pos _).le

end CLRT.Annulus.Tail

