module
public import CLRT.PosteriorChord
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

def out (δ : ℝ) (n u : Fin k → ℝ) : ℝ := if δ < strength (u-n) then 1 else 0

def clip (δ : ℝ) (n u : Fin k → ℝ) := if δ < strength (u-n) then n else u

def q₀ (δ b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :=
  (∫ u, out δ n u * q b n f u ∂directions k) / mass b n f

theorem out_meas (δ : ℝ) (n : Fin k → ℝ) : Measurable (out δ n) :=
  Measurable.ite (measurableSet_lt measurable_const (by unfold strength colSq; fun_prop))
    measurable_const measurable_const

theorem out_bounds (δ : ℝ) (n u : Fin k → ℝ) : out δ n u ∈ Icc (0:ℝ) 1 := by
  unfold out
  split <;> simp

theorem clip_meas (δ : ℝ) (n : Fin k → ℝ) : Measurable (clip δ n) :=
  Measurable.ite (measurableSet_lt measurable_const (by unfold strength colSq; fun_prop))
    measurable_const measurable_id

theorem out_integrable (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b δ : ℝ) :
    Integrable (fun u => out δ n u * q b n f u) (directions k) := by
  apply (q_int hn hl hm j b).bdd_mul (c:=1) (out_meas δ n).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (out_bounds δ n u).1]
    exact (out_bounds δ n u).2

theorem out_mass_le (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b δ : ℝ) : (∫ u, out δ n u * q b n f u ∂directions k) ≤ mass b n f :=
  integral_mono (out_integrable hn hl hm j _ _) (q_int hn hl hm j _) (fun u =>
    mul_le_of_le_one_left (q_nonneg b n f u) (out_bounds δ n u).2)

theorem out_mass_nonneg (b δ : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :
    0 ≤ ∫ u, out δ n u * q b n f u ∂directions k :=
  integral_nonneg fun _ => mul_nonneg (out_bounds _ _ _).1 (q_nonneg _ _ _ _)

theorem q₀_mem (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b δ : ℝ) : q₀ δ b n f ∈ Icc (0:ℝ) 1 := by
  have hp := out_mass_nonneg b δ n f
  have h := out_mass_le hn hl hm j b δ
  unfold q₀
  refine ⟨div_nonneg hp (hp.trans h),?_⟩
  rcases (hp.trans h).eq_or_lt with hz|hz
  · rw [← hz,div_zero]; norm_num
  exact (div_le_one hz).mpr h

theorem q₀_cancel (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b δ : ℝ) : mass b n f * q₀ δ b n f =
    ∫ u, out δ n u * q b n f u ∂directions k := by
  have hp := out_mass_nonneg b δ n f
  have h := out_mass_le hn hl hm j b δ
  rcases (hp.trans h).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact le_antisymm hp (h.trans_eq hz.symm)
  exact mul_div_cancel₀ _ hz.ne'

private theorem far_le (hb : 0 < b) (hδ : 0 < δ) (hu : colSq u = 1) (W : Fin k → ℝ) :
    out δ (direction (b • u + W)) u ≤ exp (-(δ^2/16)*b^2) * exp (colSq W/4) := by
  unfold out
  split
  · rename_i h
    have he := (mul_lt_mul_of_pos_left h hb).trans_le (displacement hu hb W)
    have hs := pow_le_pow_left₀ (mul_pos hb hδ).le he.le 2
    rw [mul_pow,mul_pow,strength_sq] at hs
    rw [← exp_add,one_le_exp_iff]
    linarith only [hs]
  positivity

/-- Replacing the posterior off the δ-cap costs exponentially little
after averaging the replaced probability over T. -/
theorem removed_mass (j : Fin k) (hb : 0 < b) (hδ : 0 < δ)
    (hl : Lip f A) (hm : Measurable f) :
    Integrable (fun T => p b f T * q₀ δ (b*strength T) (direction T) f) (gaussian 0) ∧
    (∫ T, p b f T * q₀ δ (b*strength T) (direction T) f ∂gaussian 0)
      ≤ exp (-(δ^2/16)*b^2) * Window.noiseMoment k * ∫ u, f u ^ 2 ∂directions k := by
  let g := fun v : Columns k => out δ (direction v.2) v.1
  have hg : Measurable g := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt measurable_const (by unfold direction strength colSq; fun_prop)
  obtain ⟨hi,he⟩ := controlled j hl hm hg (b:=b) (M:=1) (C:=exp (-(δ^2/16)*b^2))
    (fun u _ T => out_bounds _ _ _) (fun u hu => far_le hb hδ hu)
  have heq : average b f g =ᵐ[gaussian 0] fun T => p b f T * q₀ δ (b*strength T) (direction T) f := by
    filter_upwards [norm_positive_ae j] with T ht
    have hn := direction_unit (mt (colSq_eq_zero _).mpr ht.ne')
    rw [p,mul_assoc,q₀_cancel hn hl hm j,← integral_const_mul,average]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    unfold g kernel q
    ring
  exact ⟨hi.congr heq,(integral_congr_ae heq.symm).trans_le he⟩

private theorem small_le (hb : 0 < b) (hu : colSq u = 1) (W : Fin k → ℝ) :
    (large k b)ᶜ.indicator (1 : (Fin k → ℝ) → ℝ) (b • u + W) ≤
      exp (-(1/16)*b^2) * exp (colSq W/4) := by
  by_cases h : b • u + W ∈ (large k b)ᶜ
  · rw [indicator_of_mem h,Pi.one_apply,← exp_add,one_le_exp_iff]
    have ht : strength (b • u + W) < b/2 := lt_of_not_ge h
    have he := norm_sub_norm_le (toLp 2 (b • u) : Vec k) (toLp 2 (b • u + W))
    rw [← toLp_sub,show b • u - (b • u+W) = -W by abel,toLp_neg,norm_neg,
      toLp_smul,norm_smul,unit_vec hu,mul_one,norm_of_nonneg hb.le,vec_norm,vec_norm] at he
    have hs := pow_le_pow_left₀ (half_pos hb).le (show b/2 ≤ strength W by
      unfold strength at *; linarith only [ht,he]) 2
    rw [strength_sq] at hs
    linarith only [hs]
  rw [indicator_of_notMem h]
  positivity

/-- Cost of discarding t < b/2 in Appendix G. -/
theorem discarded_mass (j : Fin k) (hb : 0 < b) (hl : Lip f A) (hm : Measurable f) :
    IntegrableOn (p b f) (large k b)ᶜ (gaussian 0) ∧
    (∫ T in (large k b)ᶜ, p b f T ∂gaussian 0) ≤
      exp (-(1/16)*b^2) * Window.noiseMoment k * ∫ u, f u ^ 2 ∂directions k := by
  let g := fun v : Columns k => (large k b)ᶜ.indicator (1 : (Fin k → ℝ) → ℝ) v.2
  have hs := (large_meas k b).compl
  have hg : Measurable g := (measurable_one.indicator hs).comp measurable_snd
  have hp (u : Fin k → ℝ) (_ : colSq u = 1) (T : Fin k → ℝ) : g (u,T) ∈ Icc (0:ℝ) 1 := by
    by_cases ht : T ∈ (large k b)ᶜ <;> simp only [g,indicator,ht] <;> simp
  have heq : average b f g = (large k b)ᶜ.indicator (p b f) := by
    ext T
    by_cases ht : T ∈ (large k b)ᶜ
    · simp only [average,g,indicator_of_mem ht,Pi.one_apply,one_mul,p,mass,kernel,q,
        mul_left_comm (f _ ^ 2) (exp _),integral_const_mul]
    simp [average,g,indicator_of_notMem ht]
  have h := controlled j hl hm hg (C:=exp (-(1/16)*b^2)) hp (fun _ hu => small_le hb hu)
  rwa [heq,integrable_indicator_iff hs,integral_indicator hs] at h

end CLRT.Fisher.Posterior

