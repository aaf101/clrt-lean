module
public import CLRT.PosteriorMoments

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Posterior density relative to the central Gaussian measure (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

def kernel (b : ℝ) (T u : Fin k → ℝ) :=
  exp (-b^2/2) * weight (b * strength T) (direction T) u

theorem kernel_eq (b : ℝ) (T : Fin k → ℝ) (hu : colSq u = 1) :
    kernel b T u = exp (-colSq (b • u)/2) * exp (colDot (b • u) T) := by
  have hd : strength T • direction T = T := by
    by_cases h : T = 0
    · simp [h,direction]
    change strength T • ((strength T)⁻¹ • T) = T
    rw [smul_smul,mul_inv_cancel₀ (mt (strength_zero_iff _).mp h),one_smul]
  have hs (x y : Fin k → ℝ) (r : ℝ) : colDot (r • x) y = r * colDot x y := by
    rw [dot_flip]
    simpa [colDot,mul_comm] using dot_add 0 x y r
  rw [kernel,weight,colSq_smul,hu,mul_one,hs,dot_flip u T,mul_assoc,← hs _ _ (strength T)]
  rw [hd]

private theorem slice (b : ℝ) (hu : colSq u = 1) {g : (Fin k → ℝ) → ℝ} (hm : Measurable g) :
    (∫ T, g T * kernel b T u ∂gaussian 0) = ∫ W, g (b • u + W) ∂gaussian 0 := by
  have hx : Measurable (fun T => b • u + T) := measurable_const.add measurable_id
  have he := column_tilt (b • u) hm
  rw [← shifted_gaussian (b • u),integral_map_of_stronglyMeasurable hx hm.stronglyMeasurable,
    ← integral_const_mul] at he
  simpa only [fun T => kernel_eq b T hu,mul_left_comm (g _) (exp _)] using he.symm

/-- Appendix G, `eq:fisher`. Integrating against the unnormalized posterior
recovers a Gaussian shift, with absolute integrability on the product. -/
theorem integrate (j : Fin k) (b : ℝ) {g : Columns k → ℝ} (hm : Measurable g)
    {M : ℝ} (hb : ∀ u, colSq u = 1 → ∀ T, ‖g (u,T)‖ ≤ M) :
    Integrable (fun T => ∫ u, g (u,T) * kernel b T u ∂directions k) (gaussian 0) ∧
    (∫ T, ∫ u, g (u,T) * kernel b T u ∂directions k ∂gaussian 0) =
      ∫ u, ∫ W, g (u,b • u + W) ∂gaussian 0 ∂directions k := by
  let H : Columns k → ℝ := fun p => g p * kernel b p.2 p.1
  have hme : Measurable H := by
    unfold H kernel strength direction weight colSq colDot
    fun_prop
  have hi : Integrable H ((directions k).prod (gaussian 0)) := by
    rw [integrable_prod_iff hme.aestronglyMeasurable]
    constructor
    · filter_upwards [directions_unit j] with u hu
      have h1 := (integrable_exp_dot (b • u)).const_mul (exp (-colSq (b • u)/2))
      have h2 : Measurable (fun T => g (u,T)) := hm.comp (measurable_const.prodMk measurable_id)
      simp only [H,fun T => kernel_eq b T hu]
      exact h1.bdd_mul h2.aestronglyMeasurable (ae_of_all _ (hb u hu))
    · refine Integrable.of_bound hme.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable M ?_
      filter_upwards [directions_unit j] with u hu
      have h2 : Measurable (fun T => ‖g (u,T)‖) :=
        (hm.comp (measurable_const.prodMk measurable_id)).norm
      have h3 (T : Fin k → ℝ) : 0 ≤ kernel b T u := (mul_pos (exp_pos _) (exp_pos _)).le
      simp only [H,norm_mul,fun T => norm_of_nonneg (h3 T),slice b hu h2]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun W => by
        rw [norm_norm]; exact hb u hu (b • u + W)) |>.trans (by simp)
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  exact integral_congr_ae ((directions_unit j).mono fun u hu =>
    slice b hu (g := fun T => g (u,T)) (hm.comp (measurable_const.prodMk measurable_id)))

/-- Unnormalized posterior density, relative to the central law of T. -/
def p (b : ℝ) (f : (Fin k → ℝ) → ℝ) (T : Fin k → ℝ) :=
  exp (-b^2/2) * mass (b*strength T) (direction T) f

theorem density (j : Fin k) (b : ℝ) (hm : Measurable f) {M : ℝ}
    (hb : ∀ u, colSq u = 1 → |f u| ≤ M) :
    Integrable (p b f) (gaussian 0) ∧
    (∫ T, p b f T ∂gaussian 0) = ∫ u, f u ^ 2 ∂directions k := by
  have he := integrate j b (g := fun v => f v.1 ^ 2) (by fun_prop) (M:=M^2)
    (fun u hu T => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _ hu) 2)
  have hp (T : Fin k → ℝ) : (∫ u, f u ^ 2 * kernel b T u ∂directions k) = p b f T := by
    simp only [p,mass,q,kernel,← integral_const_mul,mul_left_comm (f _ ^ 2) (exp _)]
  simpa only [hp,integral_const,probReal_univ,one_smul] using he

def large (k : ℕ) (b : ℝ) := {T : Fin k → ℝ | b/2 ≤ strength T}

theorem large_meas (k : ℕ) (b : ℝ) : MeasurableSet (large k b) :=
  measurableSet_le measurable_const (by unfold strength colSq; fun_prop)

theorem large_unit (hb : 0 < b) {T : Fin k → ℝ} (ht : T ∈ large k b) :
    colSq (direction T) = 1 := by
  apply direction_unit
  change b/2 ≤ strength T at ht
  exact mt (strength_zero_iff _).mpr (by linarith)

theorem p_nonneg (b : ℝ) (f : (Fin k → ℝ) → ℝ) (T : Fin k → ℝ) :
    0 ≤ p b f T :=
  mul_nonneg (exp_pos _).le (integral_nonneg (q_nonneg _ _ _))

theorem D_meas (b : ℝ) (hm : Measurable f) :
    Measurable (fun T => D (b*strength T) (direction T) f) := by
  have hq : Measurable (fun v : Columns k =>
      q (b * strength v.1) (direction v.1) f v.2) := by
    unfold direction strength colSq q weight colDot; fun_prop
  have hf : Measurable (fun T => first (b*strength T) (direction T) f) := by
    apply Measurable.of_eval
    intro i
    exact (((measurable_pi_apply i).comp measurable_snd).mul hq).stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable (fun T => mass (b*strength T) (direction T) f) :=
    hq.stronglyMeasurable.integral_prod_right'.measurable
  apply Measurable.div _ hg
  have hd : Measurable (direction (k:=k)) := direction_measurable
  have ht : Measurable (fun T => tangential (direction T) (first (b * strength T) (direction T) f)) := by
    unfold tangential colDot; fun_prop
  exact (show Measurable (strength (k:=k)) by unfold strength colSq; fun_prop).comp ht

theorem large_bound {F H : (Fin k → ℝ) → ℝ} {C : ℝ}
    (hc : 0 < C) (hm : Measurable F) (hp : ∀ T, 0 ≤ F T)
    (hi : Integrable H (gaussian 0)) (hn : ∀ T, 0 ≤ H T)
    (h : ∀ T ∈ large k b, C * F T ≤ H T) :
    IntegrableOn F (large k b) (gaussian 0) ∧
    C * (∫ T in large k b, F T ∂gaussian 0) ≤ ∫ T, H T ∂gaussian 0 := by
  have he : (fun T => C * F T) ≤ᵐ[(gaussian 0).restrict (large k b)] H :=
    (ae_restrict_iff' (large_meas _ _)).mpr (ae_of_all _ h)
  have hi' := hi.mono_measure (Measure.restrict_le_self (s:=large k b))
  have hj := hi'.mono_nonneg (measurable_const.mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg hc.le (hp x)) he
  constructor
  · simpa only [IntegrableOn,Pi.mul_apply,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hj.const_mul C⁻¹
  · rw [← integral_const_mul]
    exact (integral_mono_ae hj hi' he).trans (setIntegral_le_integral hi (ae_of_all _ hn))

theorem p_meas (b : ℝ) (hm : Measurable f) : Measurable (p b f) := by
  have hq : Measurable (fun v : Columns k =>
      q (b * strength v.1) (direction v.1) f v.2) := by
    unfold direction strength colSq q weight colDot; fun_prop
  exact measurable_const.mul hq.stronglyMeasurable.integral_prod_right'.measurable

/-- First integrated posterior estimate in `eq:fisher`. Gradient and prior
are pulled back to the unit sphere, hence the factor B⁴. -/
theorem integrated_D (j : Fin k) (hb : 0 < b) (hl : Lip f A) (hm : Measurable f) :
    IntegrableOn (fun T => p b f T * D (b*strength T) (direction T) f ^ 2)
      (large k b) (gaussian 0) ∧
    b^4 * (∫ T in large k b, p b f T * D (b*strength T) (direction T) f ^ 2 ∂gaussian 0)
      ≤ 16 * avgEnergy f := by
  obtain ⟨hi,he⟩ := density j b (gradient_meas f) (M:=4*A)
    (fun u hu => by rw [abs_of_nonneg (show 0 ≤ gradient f u from norm_nonneg _)]; exact hl.bound hu)
  unfold avgEnergy
  rw [← he,← integral_const_mul (16:ℝ)]
  refine large_bound (C:=b^4) (b:=b) (by positivity) ((p_meas b hm).mul ((D_meas b hm).pow_const 2))
    (fun T => mul_nonneg (p_nonneg _ _ _) (sq_nonneg _)) (hi.const_mul 16)
    (fun T => mul_nonneg (by norm_num) (p_nonneg _ _ _)) ?_
  intro T ht
  have he' := tangent_bound (large_unit hb ht) hl hm j (b*strength T)
  change b/2 ≤ strength T at ht
  have hs : b^4 ≤ 4*(b*strength T)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg b)]
  refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (p_nonneg _ _ _) (sq_nonneg _))).trans ?_
  unfold p
  change _ ≤ 16 * (exp _ * energy _ _ _)
  linarith only [mul_le_mul_of_nonneg_left he' (exp_pos (-b^2/2)).le]
end CLRT.Fisher.Posterior
