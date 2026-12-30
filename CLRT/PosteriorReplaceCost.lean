module
public import CLRT.PosteriorReplacePair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing long chords in the weighted posterior comparison, Appendix G. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u T : Fin k → ℝ} {b t δ : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {g : Columns k → ℝ}

/-- Posterior-weighted conditional expectation, including the density p. -/
def evaluate (b : ℝ) (f : (Fin k → ℝ) → ℝ) (g : Columns k → ℝ) (T : Fin k → ℝ) :=
  p b f T * ∫ u, g (u,T) ∂law (b*strength T) (direction T) f

theorem evaluate_meas (b : ℝ) (hm : Measurable f) (hg : Measurable g) :
    Measurable (evaluate b f g) := by
  have hq : Measurable (fun v : Columns k => q (b * strength v.1) (direction v.1) f v.2) := by
    unfold direction strength colSq q weight colDot; fun_prop
  have hj := (hg.comp measurable_swap).mul hq
  unfold evaluate
  simp_rw [law_integral _ _ hm]
  exact (p_meas b hm).mul (hj.stronglyMeasurable.integral_prod_right'.measurable.div
     hq.stronglyMeasurable.integral_prod_right'.measurable)

theorem evaluate_bound (j : Fin k) (b : ℝ) (hl : Lip f A) (hm : Measurable f)
    (hg : ∀ u, colSq u = 1 → ∀ T : Fin k → ℝ, |g (u,T)| ≤ 1)
    (ht : colSq (direction T) = 1) : |evaluate b f g T| ≤ p b f T := by
  by_cases hz : 0 < mass (b*strength T) (direction T) f
  · let _ := law_prob j ht hl hm hz
    rw [evaluate,abs_mul,abs_of_nonneg (p_nonneg _ _ _)]
    apply mul_le_of_le_one_right (p_nonneg _ _ _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans (by simp)
    filter_upwards [law_unit j (b*strength T) (direction T) f] with u hu
    rw [Real.norm_eq_abs]
    exact hg u hu T
  have he : mass (b*strength T) (direction T) f = 0 :=
    le_antisymm (le_of_not_gt hz) (integral_nonneg (q_nonneg _ _ _))
  simp [evaluate,p,he]

theorem evaluate_int (j : Fin k) (b : ℝ) (hl : Lip f A) (hm : Measurable f)
    (hg : Measurable g) (hu : ∀ u, colSq u = 1 → ∀ T : Fin k → ℝ, |g (u,T)| ≤ 1) :
    Integrable (evaluate b f g) (gaussian 0) := by
  obtain ⟨r,hr⟩ := hl.bounded j
  have hi := (density j b hm (M:=r) (fun u h => (hr u h).2)).1
  apply hi.mono' (evaluate_meas b hm hg).aestronglyMeasurable
  filter_upwards [norm_positive_ae j] with T ht
  rw [Real.norm_eq_abs]
  exact evaluate_bound j b hl hm hu (direction_unit (mt (colSq_eq_zero _).mpr ht.ne'))

def revised (δ b : ℝ) (f : (Fin k → ℝ) → ℝ) (g : Columns k → ℝ) (T : Fin k → ℝ) :=
  (large k b).indicator (evaluate b f (fun r => g (clip δ (direction r.2) r.1,r.2))) T

theorem revised_meas (δ b : ℝ) (hm : Measurable f) (hg : Measurable g) :
    Measurable (revised δ b f g) := by
  have hc : Measurable (fun r : Columns k => clip δ (direction r.2) r.1) := by
    have hd : Measurable (fun r : Columns k => direction r.2) :=
      direction_measurable.comp measurable_snd
    have hs : Measurable (fun r : Columns k => strength (r.1-direction r.2)) := by
      unfold strength colSq
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hs) hd measurable_fst
  exact (evaluate_meas b hm (hg.comp (hc.prodMk measurable_snd))).indicator (large_meas k b)

theorem revised_value (δ b : ℝ) (hg : Measurable g) (ht : T ∈ large k b) :
    revised δ b f g T = p b f T * ∫ u, g (u,T) ∂(law (b*strength T) (direction T) f).map
        (clip δ (direction T)) := by
  rw [revised,indicator_of_mem ht,integral_map (clip_meas _ _).aemeasurable
    (show Measurable (fun u => g (u,T)) from hg.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  rfl

private theorem removed_point {P : Measure (Fin k → ℝ)} [IsProbabilityMeasure P]
    (hn : colSq n = 1) (hs : ∀ᵐ u ∂P, colSq u = 1)
    (hg : Measurable g) (hu : ∀ u, colSq u = 1 → ∀ T : Fin k → ℝ, |g (u,T)| ≤ 1)
    (T : Fin k → ℝ) (δ : ℝ) :
    |(∫ u, g (u,T) ∂P) - ∫ u, g (clip δ n u,T) ∂P| ≤ 2 * ∫ u, out δ n u ∂P := by
  have hi (c : (Fin k → ℝ) → (Fin k → ℝ)) (hm : Measurable c)
      (hc : ∀ u, colSq u = 1 → colSq (c u) = 1) :
      Integrable (fun u => g (c u,T)) P := by
    apply Integrable.of_bound (hg.comp (hm.prodMk measurable_const)).aestronglyMeasurable 1
    filter_upwards [hs] with u h
    rw [Real.norm_eq_abs]
    exact hu _ (hc _ h) _
  have he : Integrable (out δ n) P := by
    apply Integrable.of_bound (out_meas δ n).aestronglyMeasurable 1
    exact ae_of_all _ fun u => by
      rw [norm_of_nonneg (out_bounds _ _ _).1]
      exact (out_bounds _ _ _).2
  have h1 : Integrable (fun u => g (u,T)) P := hi id measurable_id (fun _ h => h)
  rw [← integral_sub h1 (hi (clip δ n) (clip_meas _ _) (fun _ h => clip_unit hn h δ)),
    ← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (he.const_mul _)
  filter_upwards [hs] with u h
  rw [Real.norm_eq_abs]
  unfold clip out
  split
  · exact (abs_sub _ _).trans (by linarith only [hu u h T,hu n hn T])
  simp

theorem cost_le (j : Fin k) (b : ℝ) (δ : ℝ) (hl : Lip f A) (hm : Measurable f)
    (hg : Measurable g) (hu : ∀ u, colSq u = 1 → ∀ T : Fin k → ℝ, |g (u,T)| ≤ 1)
    (ht : colSq (direction T) = 1) :
    ‖evaluate b f g T - revised δ b f g T‖ ≤
      (large k b)ᶜ.indicator (p b f) T + 2 * (p b f T * q₀ δ (b*strength T) (direction T) f) := by
  rw [Real.norm_eq_abs]
  by_cases h : T ∈ large k b
  · rw [indicator_of_notMem (show T ∉ (large k b)ᶜ from not_not.mpr h),zero_add,
      revised,indicator_of_mem h,evaluate,evaluate,← mul_sub,abs_mul,
      abs_of_nonneg (p_nonneg _ _ _),mul_left_comm 2]
    by_cases hz : 0 < mass (b*strength T) (direction T) f
    · let _ := law_prob j ht hl hm hz
      rw [← law_out _ _ _ hm]
      exact mul_le_mul_of_nonneg_left (removed_point ht (law_unit j _ _ _) hg hu T δ) (p_nonneg _ _ _)
    have he : mass (b*strength T) (direction T) f = 0 :=
      le_antisymm (le_of_not_gt hz) (integral_nonneg (q_nonneg _ _ _))
    simp [p,he]
  rw [indicator_of_mem (show T ∈ (large k b)ᶜ from h),revised,indicator_of_notMem h,sub_zero]
  exact (evaluate_bound j b hl hm hu ht).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (mul_nonneg (p_nonneg _ _ _) (q₀_mem ht hl hm j _ δ).1)))

theorem cost (j : Fin k) (hb : 0 < b) (hδ : 0 < δ) (hl : Lip f A) (hm : Measurable f)
    (hg : Measurable g) (hu : ∀ u, colSq u = 1 → ∀ T : Fin k → ℝ, |g (u,T)| ≤ 1) :
    Integrable (revised δ b f g) (gaussian 0) ∧
    |(∫ T, evaluate b f g T ∂gaussian 0) - ∫ T, revised δ b f g T ∂gaussian 0| ≤
      (exp (-(1/16)*b^2) + 2*exp (-(δ^2/16)*b^2)) * Window.noiseMoment k *
        ∫ u, f u ^ 2 ∂directions k := by
  obtain ⟨hi,h₁⟩ := discarded_mass j hb hl hm
  obtain ⟨hj,h₂⟩ := removed_mass j hb hδ hl hm
  have hx := evaluate_int j b hl hm hg hu
  have hh := (integrable_indicator_iff (large_meas k b).compl).mpr hi
  let F := fun T => (large k b)ᶜ.indicator (p b f) T +
    2 * (p b f T * q₀ δ (b*strength T) (direction T) f)
  have hF : Integrable F (gaussian 0) := hh.add (hj.const_mul 2)
  have he : ∀ᵐ T ∂gaussian 0, ‖evaluate b f g T - revised δ b f g T‖ ≤ F T := by
    filter_upwards [norm_positive_ae j] with T ht
    exact cost_le j b δ hl hm hg hu (direction_unit (mt (colSq_eq_zero _).mpr ht.ne'))
  have hd : Integrable (evaluate b f g - revised δ b f g) (gaussian 0) :=
    hF.mono' ((evaluate_meas _ hm hg).sub (revised_meas _ _ hm hg)).aestronglyMeasurable he
  have hr : Integrable (revised δ b f g) (gaussian 0) := by
    simpa only [sub_sub_cancel] using hx.sub hd
  refine ⟨hr,?_⟩
  rw [← integral_sub hx hr,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hF he).trans
  unfold F
  rw [integral_add hh (hj.const_mul 2),integral_const_mul,integral_indicator (large_meas k b).compl]
  linarith only [h₁,h₂]

/-- The total change from dropping t<b/2 and replacing U by n outside
the δ-cap is exponentially small, uniformly in both signs and all a. -/
theorem paired_cost (j : Fin k) (hb : 0 < b) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hl : Lip f A) (hm : Measurable f) (a : ℝ) {h : Columns k → ℝ} (hh : Measurable h)
    (hu : ∀ p, |h p| ≤ 1) :
    |(∫ T, evaluate b f (pairedEffect a h) T ∂gaussian 0) -
      ∫ T, revised δ b f (pairedEffect a h) T ∂gaussian 0| ≤
      3 * exp (-(δ^2/16)*b^2) * Window.noiseMoment k * ∫ u, f u ^ 2 ∂directions k := by
  apply (cost j hb hδ.1 hl hm (pairedEffect_meas a hh) (fun _ h => pairedEffect_bound a hu h)).2.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => (exp_pos _).le)
  have he : exp (-(1/16)*b^2) ≤ exp (-(δ^2/16)*b^2) := by
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hδ.1,hδ.2]) (sq_nonneg _)
  linarith

theorem revised_cosh (j : Fin k) (hb : 0 < b) (δ : ℝ) (hl : Lip f A)
    (hm : Measurable f) (a : ℝ) {h : Columns k → ℝ} (hh : Measurable h)
    (hu : ∀ p, |h p| ≤ 1) (ht : T ∈ large k b) :
    let μ := (law (b*strength T) (direction T) f).map (clip δ (direction T))
    revised δ b f (pairedEffect a h) T =
      p b f T * ∫ S, h (S,T) * (exp (-(a^2)/2) * H μ a S) ∂gaussian 0 := by
  dsimp only
  rw [revised_value _ _ (pairedEffect_meas a hh) ht]
  by_cases hz : 0 < mass (b*strength T) (direction T) f
  · let _ := law_prob j (large_unit hb ht) hl hm hz
    rw [effect_average (clipped_unit (large_unit hb ht) (law_unit j _ _ _) _) a hh hu]
  have he : mass (b*strength T) (direction T) f = 0 :=
    le_antisymm (le_of_not_gt hz) (integral_nonneg (q_nonneg _ _ _))
  simp [p,he]

end CLRT.Fisher.Posterior

