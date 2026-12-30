module
public import CLRT.PosteriorLaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Second integrated posterior estimate and noise tails (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

theorem displacement (hu : colSq u = 1) (hb : 0 < b) (W : Fin k → ℝ) :
    b * strength (u - direction (b • u + W)) ≤ 2 * strength W := by
  let T := b • u + W
  have he : (strength T) • direction T = T := by
    by_cases h : T = 0
    · simp [h,direction]
    change strength T • ((strength T)⁻¹ • T) = T
    rw [smul_smul,mul_inv_cancel₀ (mt (strength_zero_iff _).mp h),one_smul]
  have hn : ‖(toLp 2 (direction T) : Vec k)‖ ≤ 1 := by
    by_cases h : T = 0
    · simp [h,direction]
    exact (unit_vec (direction_unit h)).le
  have hs : |b - strength T| ≤ strength W := by
    have ha := abs_norm_sub_norm_le (toLp 2 T : Vec k) (toLp 2 (b • u))
    have ht : T - b • u = W := add_sub_cancel_left _ _
    rw [← toLp_sub,ht,toLp_smul,norm_smul,unit_vec hu,mul_one,Real.norm_of_nonneg hb.le,
      vec_norm,vec_norm] at ha
    rw [abs_sub_comm]; exact ha
  have hx : b • (u - direction T) = -(W + (b - strength T) • direction T) := by
    rw [sub_smul,he,smul_sub]
    unfold T
    abel
  change b * strength (u - direction T) ≤ _
  have hh := norm_add_le (toLp 2 W : Vec k) (toLp 2 ((b - strength T) • direction T))
  rw [← toLp_add,← norm_neg,← toLp_neg,← hx,toLp_smul,norm_smul,Real.norm_of_nonneg hb.le,
    toLp_smul,norm_smul,Real.norm_eq_abs] at hh
  have hl := mul_le_of_le_one_right (abs_nonneg (b - strength T)) hn
  rw [vec_norm,vec_norm] at hh
  unfold strength at *
  linarith only [hh,hl,hs]

private theorem fourth (hu : colSq u = 1) (hb : 0 < b) (W : Fin k → ℝ) :
    b^4 * chordSq (direction (b • u+W)) u ^ 2 ≤ 1024 * exp (colSq W/4) := by
  have ha := pow_le_pow_left₀ (mul_nonneg hb.le (sqrt_nonneg _))
    (displacement hu hb W) 4
  have hs (x : Fin k → ℝ) : strength x ^ 4 = colSq x ^ 2 := by rw [← strength_sq]; ring
  rw [mul_pow,mul_pow,← show strength (u - direction (b • u + W)) =
    √(colSq (u - direction (b • u + W))) from rfl,hs,hs] at ha
  have hp : 0 ≤ colSq W := (strength_sq W) ▸ (sq_nonneg _)
  have h := pow_le_pow_left₀ (by positivity) (show colSq W/8 ≤ exp (colSq W/8) from
    by linarith [add_one_le_exp (colSq W/8)]) 2
  rw [sq (exp _),← exp_add,show colSq W/8+colSq W/8 = colSq W/4 by ring] at h
  unfold chordSq
  linarith only [ha,h]

def average (b : ℝ) (f : (Fin k → ℝ) → ℝ) (g : Columns k → ℝ) (T : Fin k → ℝ) :=
  ∫ u, (g (u,T) * f u ^ 2) * kernel b T u ∂directions k

theorem controlled (j : Fin k) (hl : Lip f A) (hm : Measurable f)
    {g : Columns k → ℝ} (hg : Measurable g) {M C : ℝ}
    (hp : ∀ u, colSq u = 1 → ∀ T, g (u,T) ∈ Icc 0 M)
    (hn : ∀ u, colSq u = 1 → ∀ W, g (u,b • u + W) ≤ C * exp (colSq W/4)) :
    Integrable (average b f g) (gaussian 0) ∧
    (∫ T, average b f g T ∂gaussian 0) ≤
      C * Window.noiseMoment k * ∫ u, f u ^ 2 ∂directions k := by
  obtain ⟨r,hr⟩ := hl.bounded j
  obtain ⟨hi,he⟩ := integrate j b (g:=fun v => g v * f v.1 ^ 2) (by fun_prop)
    (M:=M*r^2) (fun u hu T => by
      rw [norm_mul,norm_pow,norm_of_nonneg (hp _ hu _).1,Real.norm_eq_abs]
      exact mul_le_mul (hp _ hu _).2 (pow_le_pow_left₀ (hr u hu).1 (hr u hu).2 _)
        (sq_nonneg _) ((hp u hu T).1.trans (hp u hu T).2))
  refine ⟨hi,?_⟩
  have hf : Integrable (fun u => f u ^ 2) (directions k) := by
    refine Integrable.of_bound (by fun_prop) (r^2) ?_
    filter_upwards [directions_unit j] with u hu
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (hr u hu).1 (hr u hu).2 _
  unfold average
  rw [he,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hf.const_mul _) ?_
  · filter_upwards [directions_unit j] with u hu
    exact integral_nonneg fun W => mul_nonneg (hp u hu _).1 (sq_nonneg _)
  filter_upwards [directions_unit j] with u hu
  simp only [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold Window.noiseMoment
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun W => (hp u hu (b • u+W)).1)
    ((noise_exp k).const_mul _) (ae_of_all _ (hn _ hu))

theorem V₂_meas (b : ℝ) (hm : Measurable f) :
    Measurable (fun T => V₂ (b*strength T) (direction T) f) := by
  have hq : Measurable (fun v : Columns k =>
      q (b * strength v.1) (direction v.1) f v.2) := by
    unfold direction strength colSq q weight colDot; fun_prop
  have hc : Measurable (fun v : Columns k => chordSq (direction v.1) v.2) := by
    unfold direction chordSq colSq; fun_prop
  exact (hc.mul hq).stronglyMeasurable.integral_prod_right'.measurable.div
    hq.stronglyMeasurable.integral_prod_right'.measurable

private theorem chord_max (hu : colSq u = 1) (T : Fin k → ℝ) :
    chordSq (direction T) u ∈ Icc (0:ℝ) 4 := by
  by_cases h : T = 0
  · simp [h,chordSq,direction,hu,show (1:ℝ) ≤ 4 by norm_num]
  exact chord_bounds (direction_unit h) hu

/-- Second integrated posterior estimate in `eq:fisher`. -/
theorem integrated_V₂ (j : Fin k) (hb : 0 < b) (hl : Lip f A) (hm : Measurable f) :
    IntegrableOn (fun T => p b f T * V₂ (b*strength T) (direction T) f ^ 2)
      (large k b) (gaussian 0) ∧
    b^4 * (∫ T in large k b, p b f T * V₂ (b*strength T) (direction T) f ^ 2 ∂gaussian 0)
      ≤ 1024 * Window.noiseMoment k * ∫ u, f u ^ 2 ∂directions k := by
  let g : Columns k → ℝ := fun v => b^4 * chordSq (direction v.2) v.1 ^ 2
  have hg : Measurable g := by unfold g direction chordSq colSq; fun_prop
  obtain ⟨hi,he⟩ := controlled j hl hm hg (b:=b) (M:=b^4 * 4^2) (C:=1024)
    (fun u hu T => ⟨mul_nonneg (by positivity) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (chord_max hu T).1
        (chord_max hu T).2 2) (by positivity)⟩) (fun _ hu => fourth hu hb)
  have ha (T : Fin k → ℝ) : 0 ≤ average b f g T :=
    integral_nonneg fun u => by unfold g kernel weight; positivity
  have h := large_bound (b:=b) (C:=b^4) (by positivity)
    ((p_meas b hm).mul ((V₂_meas b hm).pow_const 2))
    (fun T => mul_nonneg (p_nonneg _ _ _) (sq_nonneg _)) hi ha
  suffices hh : ∀ T ∈ large k b, b^4 * (p b f T * V₂ (b*strength T) (direction T) f ^ 2)
      ≤ average b f g T from ⟨(h hh).1,(h hh).2.trans he⟩
  intro T ht
  have hw := mul_le_mul_of_nonneg_left (chord_bound (large_unit hb ht) hl hm j (b*strength T))
    (show 0 ≤ b^4 * exp (-b^2/2) by positivity)
  rw [← integral_const_mul] at hw
  unfold average p
  refine le_trans (le_of_eq (by ring : _ = b^4 * exp (-b^2/2) *
    (mass (b*strength T) (direction T) f * V₂ (b*strength T) (direction T) f ^ 2))) ?_
  apply hw.trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with u
  unfold g kernel q
  ring
end CLRT.Fisher.Posterior
