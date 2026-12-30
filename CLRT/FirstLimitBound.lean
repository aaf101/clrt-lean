module

public import CLRT.FirstLimitCritical
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Gaussian bound for type II error

The rank-one mean itself is an admissible fit. Thus the smaller Gram
eigenvalue never exceeds the squared norm of the two noise columns.
On acceptance a large first mean requires large noise, independently
of the strength of the second mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology WithLp

namespace CLRT.FirstOrder

open Conditional (gaussian)

variable {k n : ℕ} {α : ℝ}

private theorem noise_moment (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun p : Columns k =>
      Real.exp (c * (colSq p.1 + colSq p.2))) (columnsLaw 0 0) := by
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Vec k))
  have he : (gaussian (0 : Fin k → ℝ)).map (toLp 2) = stdGaussian (Vec k) :=
    map_pi_eq_stdGaussian
  rw [← he] at hi
  have hs : Integrable (fun p => Real.exp (c * colSq p)) (gaussian (0 : Fin k → ℝ)) := by
    simpa only [Function.comp_def,norm_sq_col] using
      hi.comp_measurable (PiLp.continuous_toLp 2 _).measurable
  refine ⟨c,hc,?_⟩
  simp only [mul_add,Real.exp_add]
  exact hs.mul_prod hs

private theorem rank_one_noise (u s t : Fin k → ℝ) (a b : ℝ) :
    let S := a • u + s
    let T := b • u + t
    gramMinus (colSq S) (colSq T) (colDot S T) ≤ colSq s + colSq t := by
  intro S T
  obtain ⟨m,v,w,hv,h₁,h₂⟩ := normalize_rank_one u a b
  refine (rankOneRSS_min S T).2 ⟨m,v,w,hv,?_⟩
  simp only [rankOneRSS,colSq,S,T,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₁,h₂,
    add_sub_cancel_left,Finset.sum_add_distrib]


private theorem shift_sq (u s : Fin k → ℝ) (hu : colSq u = 1) (a : ℝ) :
    a^2 ≤ 2 * colSq (a • u + s) + 2 * colSq s := by
  have h : colSq (a • u) = a^2 := by rw [colSq_smul,hu,mul_one]
  refine h.ge.trans ?_
  simp only [colSq,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by linarith only [sq_nonneg ((a • u) j + 2*s j)]

private theorem acceptance_noise (hα : α ∈ Ioo (0:ℝ) 1) (u s t : Fin (n+1) → ℝ)
    (hu : colSq u = 1) (a b : ℝ) :
    let S := a • u + s
    let T := b • u + t
    lrStatistic (colSq S) (colSq T) (colDot S T) ≤ cutoff hα n (colSq T) →
      a^2 ≤ 2 * cutoff hα n 0 + 4 * (colSq s + colSq t) := by
  intro S T hl
  have h := rank_one_noise u s t a b
  have ht : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := hl.trans (cutoff_upper n hα _)
  unfold lrStatistic at he
  dsimp only [gramMinus] at h
  unfold S T at he
  linarith only [h,he,ht,shift_sq u s hu a]

private theorem pointwise_error (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+1) → ℝ) (hu : colSq u = 1) (a b : ℝ) {c : ℝ} (hc : 0 < c)
    (p : Columns (n+1)) :
    1 - (asTest (levelRule hα n) (n+1)).reject (a • u + p.1,b • u + p.2) ≤
      Real.exp (c * (colSq p.1 + colSq p.2)) * Real.exp (c/2*cutoff hα n 0) *
        Real.exp (-(c/4)*a^2) := by
  rw [level_reject]
  split
  · rw [sub_self]
    positivity
  · rename_i hh
    rw [sub_zero,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    have h := acceptance_noise hα u p.1 p.2 hu a b (le_of_not_gt hh)
    linarith only [mul_le_mul_of_nonneg_left h hc.le]


private theorem joint_noise (ψ : Test Data) (u : Fin k → ℝ) (a b : ℝ) :
    1 - meanPower ψ a b u = ∫ p : Columns k,
      1 - (asTest ψ k).reject (a • u + p.1,b • u + p.2) ∂columnsLaw 0 0 := by
  have hs (m : Fin k → ℝ) : MeasurePreserving (fun x => m+x) (gaussian 0) (gaussian m) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian m⟩
  have hm : MeasurePreserving (fun p => (a • u + p.1,b • u + p.2))
      (columnsLaw 0 0) (columnsLaw (a • u) (b • u)) := (hs (a • u)).prod (hs (b • u))
  have hi := (asTest ψ k).integrable (columnsLaw (a • u) (b • u))
  have he := integral_map_of_stronglyMeasurable (μ := columnsLaw (k := k) 0 0)
    hm.measurable (measurable_const.sub (asTest ψ k).measurable).stronglyMeasurable (f :=
      fun p => 1 - (asTest ψ k).reject p)
  rw [hm.map_eq,integral_sub (integrable_const _) hi, integral_const] at he
  simpa only [probReal_univ,one_smul,meanPower] using he

/-- `prop:firstorder`. Uniform exponential envelope for the CLRT
acceptance probability in every dimension k = n+1. -/
theorem miss_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (a b : ℝ) (u : Fin (n+1) → ℝ), colSq u = 1 →
      1 - meanPower (levelRule hα n) a b u ≤ C * Real.exp (-γ*a^2) := by
  obtain ⟨c,hc,hi⟩ := noise_moment (n+1)
  let f := fun p : Columns (n+1) => Real.exp (c*(colSq p.1+colSq p.2))
  let C := (∫ p, f p ∂columnsLaw 0 0) * Real.exp (c/2*cutoff hα n 0)
  refine ⟨|C|+1,c/4,by positivity,by positivity,?_⟩
  intro a b u hu
  have h₁ : C ≤ |C|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  rw [joint_noise]
  unfold C
  rw [← integral_mul_const,← integral_mul_const]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun p => sub_nonneg.mpr ((asTest (levelRule hα n) (n+1)).bounds _).2)
    ((hi.mul_const _).mul_const _) (ae_of_all _ (pointwise_error n hα u hu a b hc))

end CLRT.FirstOrder
