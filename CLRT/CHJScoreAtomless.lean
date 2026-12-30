module

public import CLRT.CHJScoreBounds
public import CLRT.CHJQuantileDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.CHJ
open Inversion Conditional
variable {k n : ℕ}

private theorem strict_average {f g : ℝ × (Fin k → ℝ) → ℝ}
    (hf : Integrable f (mix k)) (hg : Integrable g (mix k))
    (hs : ∀ᵐ p ∂mix k, f p < g p) :
    (∫ p, f p ∂mix k) < ∫ p, g p ∂mix k := by
  have hw : f ≤ᵐ[mix k] g := hs.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_mono_ae hf hg hw) ?_
  intro he
  have h : (∫ p, (g-f) p ∂mix k) = 0 := by rw [integral_sub' hg hf,he,sub_self]
  have hn : 0 ≤ᵐ[mix k] g-f := hw.mono (fun _ h => sub_nonneg.mpr h)
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp h
  obtain ⟨p,hp,hp'⟩ := (hs.and heq).exists
  exact (sub_pos.mpr hp).ne' hp'

private theorem direction_nonzero (j : Fin k) :
    ∀ᵐ u ∂directions k, u j ≠ 0 := by
  have h : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hj : ∀ᵐ s ∂gaussian (0 : Fin k → ℝ), s j ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact Measure.pi_hyperplane (fun _ => gaussianReal 0 1) j 0
  unfold directions
  apply (ae_map_iff direction_measurable.aemeasurable _).mpr
  · filter_upwards [hj,norm_positive_ae j] with s hs hp
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hp).ne') hs
  · exact (measurableSet_eq_fun (show Measurable (fun x : Fin k → ℝ => x j) from
      measurable_pi_apply j) (measurable_const (a := (0:ℝ)))).compl

private theorem nonzero_slope (δ R : ℝ) (hR : 0 < R) (j : Fin k) :
    ∀ᵐ p ∂mix k, R * p.2 j * (coefficient (prior δ) p.1).1 ≠ 0 := by
  have h : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hβ : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (prior δ).β₀ := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact measure_singleton _
  unfold mix
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hβ,
    Measure.quasiMeasurePreserving_snd.ae (direction_nonzero j)] with p hp hu
  exact mul_ne_zero (mul_ne_zero hR.ne' hu) (div_ne_zero
    (((prior δ).identified_iff p.1 1).mpr ⟨one_ne_zero,hp⟩) (axisNorm_pos _ _).ne')

private def line (j : Fin (n+1)) (s : Fin n → ℝ) (t : Fin (n+1) → ℝ) (x : ℝ) :
    Columns (n+1) :=
  (Fin.insertNth (α := fun _ => ℝ) j x s,t)

private theorem exponent_line (δ R : ℝ) (j : Fin (n+1)) (s : Fin n → ℝ) (t : Fin (n+1) → ℝ)
    (p : ℝ × (Fin (n+1) → ℝ)) (x : ℝ) :
    R * exponent δ (line j s t x) p =
      R * p.2 j * (coefficient (prior δ) p.1).1 * x + R * exponent δ (line j s t 0) p := by
  simp only [exponent,colDot,fitColumn,line]
  rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove (fun i =>
    p.2 i * ((coefficient (prior δ) p.1).1 * Fin.insertNth (α := fun _ => ℝ) j 0 s i +
      (coefficient (prior δ) p.1).2 * t i)) j]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

private theorem affine_exp {m : ℝ} (hm : m ≠ 0) (c : ℝ) :
    StrictConvexOn ℝ univ (fun x => Real.exp (m*x+c)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hn : m*x+c ≠ m*y+c :=
    fun he => hxy (mul_left_cancel₀ hm (add_right_cancel he))
  have he : m*(a • x + b • y)+c = a • (m*x+c) + b • (m*y+c) := by
    simp only [smul_eq_mul]
    linarith only [congrArg (· * c) hab]
  dsimp only
  rw [he]
  exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hn ha hb hab

private theorem score_strict (δ R : ℝ) (hR : 0 < R)
    (j : Fin (n+1)) (s : Fin n → ℝ) (t : Fin (n+1) → ℝ) :
    StrictConvexOn ℝ univ (fun x => score δ R (line j s t x)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [score,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((score_int j δ R _).const_mul a) ((score_int j δ R _).const_mul b)]
  refine strict_average (score_int j δ R _) (((score_int j δ R _).const_mul a).add
    ((score_int j δ R _).const_mul b)) ?_
  filter_upwards [nonzero_slope δ R hR j] with p hp
  rw [exponent_line δ R j s t p (a*x+b*y),exponent_line δ R j s t p x,
    exponent_line δ R j s t p y]
  exact (affine_exp hp _).2 hx hy hxy ha hb hab

private theorem line_null (δ R : ℝ) (hR : 0 < R)
    (j : Fin (n+1)) (s : Fin n → ℝ) (t : Fin (n+1) → ℝ) (r : ℝ) :
    ∀ᵐ x ∂gaussianReal 0 1, score δ R (line j s t x) ≠ r := by
  have h : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp only [not_ne_iff]
  apply Set.Countable.measure_zero
  apply Set.Finite.countable
  apply Set.finite_of_forall_not_lt_lt
  intro x hx y hy z hz hxy hyz
  have hseg : y ∈ openSegment ℝ x z := by
    rw [openSegment_eq_Ioo (hxy.trans hyz)]
    exact ⟨hxy,hyz⟩
  have hf := (score_strict δ R hR j s t).lt_on_openSegment
    (mem_univ x) (mem_univ z) (hxy.trans hyz).ne hseg
  simp only [mem_ofPred_eq] at hx hy hz
  simp only [hx,hy,hz,max_self,lt_self_iff_false] at hf

/-- Appendix `sec:chjproof`. A single Gaussian coordinate suffices:
strict convexity in that coordinate gives finite level sets on every
line, and Fubini then excludes atoms at fixed second column. -/
theorem score_atomless (n : ℕ) (δ R : ℝ) (hR : 0 < R) :
    Atomless (k := n+1) (score δ R) := by
  intro t r
  let j : Fin (n+1) := 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
  have he := measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => ℝ) (fun _ => gaussianReal 0 1) j
  have hs : ∀ᵐ p ∂(gaussian (0 : Fin n → ℝ)).prod (gaussianReal 0 1),
      score δ R (e.symm p.swap,t) ≠ r := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · exact ae_of_all _ fun s => line_null δ R hR j s t r
    · have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => score δ R (e.symm p.swap,t)) :=
        (score_measurable _ δ R).comp
          ((e.symm.measurable.comp measurable_swap).prodMk measurable_const)
      exact (measurableSet_eq_fun hm (measurable_const (a := r))).compl
  have hs' : ∀ᵐ p ∂(gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ)),
      score δ R (e.symm p,t) ≠ r :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hs
  filter_upwards [he.quasiMeasurePreserving.ae hs'] with s h
  change score δ R (e.symm (e s),t) ≠ r at h
  rwa [e.symm_apply_apply] at h

/-- Appendix `sec:chjproof`. Taking a positive multiple of the logarithm
preserves the absence of atoms on every fixed second-column slice. -/
theorem logScore_atomless (n : ℕ) (δ R : ℝ) (hR : 0 < R) :
    Atomless (k := n+1) (logScore δ R) := by
  intro t x
  filter_upwards [score_atomless n δ R hR t (Real.exp (x*R))] with s hs
  intro h
  apply hs
  have he := (div_eq_iff hR.ne').mp h
  rw [← he,Real.exp_log (score_pos 0 δ R (s,t))]

end CLRT.CHJ
