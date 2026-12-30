module
public import CLRT.PosteriorReplaceBound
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

def paired (a : ℝ) (u S : Fin k → ℝ) := exp (-(a^2)/2) * cosh (a * colDot u S)

theorem paired_pos (a : ℝ) (u S : Fin k → ℝ) : 0 < paired a u S :=
  mul_pos (exp_pos _) (cosh_pos _)

private theorem tilt_int (u : Fin k → ℝ) (a : ℝ) :
    Integrable (fun S => exp (a * colDot u S)) (gaussian 0) := by
  have he (S : Fin k → ℝ) : colDot (a • u) S = a * colDot u S := by
    simp [colDot, Finset.mul_sum, mul_assoc]
  simpa only [he] using integrable_exp_dot (a • u)

theorem paired_int (u : Fin k → ℝ) (a : ℝ) : Integrable (paired a u) (gaussian 0) := by
  unfold paired
  simp only [cosh_eq,← neg_mul]
  exact (((tilt_int u a).add (tilt_int u (-a))).div_const _).const_mul _

private theorem tilt_mean (hu : colSq u = 1) (a : ℝ) :
    exp (-(a^2)/2) * (∫ S, exp (a * colDot u S) ∂gaussian 0) = 1 := by
  have he (S : Fin k → ℝ) : colDot (a • u) S = a * colDot u S := by
    simp [colDot,Finset.mul_sum,mul_assoc]
  simpa only [he,colSq_smul,hu,mul_one,one_mul,integral_const,probReal_univ,one_smul] using
    (column_tilt (a • u) (f:=fun _ => 1) measurable_const).symm

/-- Both signs of the shift have null expectation one. -/
theorem paired_mean (hu : colSq u = 1) (a : ℝ) :
    (∫ S, paired a u S ∂gaussian 0) = 1 := by
  simp only [paired,cosh_eq,← neg_mul,integral_const_mul,integral_div,
    integral_add (tilt_int u a) (tilt_int u (-a))]
  have hn := tilt_mean hu (-a)
  rw [neg_sq] at hn
  linarith only [hn,tilt_mean hu a]

def pairedEffect (a : ℝ) (h : Columns k → ℝ) (r : Columns k) :=
  ∫ S, h (S,r.2) * paired a r.1 S ∂gaussian 0

theorem pairedEffect_meas (a : ℝ) {h : Columns k → ℝ} (hm : Measurable h) :
    Measurable (pairedEffect a h) := by
  have hh : Measurable (fun p : Columns k × (Fin k → ℝ) => h (p.2,p.1.2) * paired a p.1.1 p.2) := by
    unfold paired colDot
    fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem pairedEffect_bound (a : ℝ) {h : Columns k → ℝ} (hb : ∀ p, |h p| ≤ 1)
    (hu : colSq u = 1) (T : Fin k → ℝ) : |pairedEffect a h (u,T)| ≤ 1 := by
  rw [pairedEffect,← Real.norm_eq_abs]
  apply le_trans _ (paired_mean hu a).le
  apply norm_integral_le_of_norm_le (paired_int u a)
  refine ae_of_all _ fun S => ?_
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (paired_pos _ _ _).le]
  exact mul_le_of_le_one_left (paired_pos _ _ _).le (hb _)

/-- Conditional pairing and posterior averaging give precisely the
likelihood H weighted by exp(−a²/2) in Appendix G. -/
theorem effect_average {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, colSq u = 1) (a : ℝ) {h : Columns k → ℝ} (hm : Measurable h)
    (hb : ∀ p, |h p| ≤ 1) (T : Fin k → ℝ) :
    (∫ u, pairedEffect a h (u,T) ∂μ) =
    ∫ S, h (S,T) * (exp (-(a^2)/2) * H μ a S) ∂gaussian 0 := by
  let g : Columns k → ℝ := fun p => h (p.2,T) * paired a p.1 p.2
  have hg : Measurable g := by unfold g paired colDot; fun_prop
  have hi : Integrable g (μ.prod (gaussian 0)) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    constructor
    · filter_upwards with u
      exact (paired_int u a).bdd_mul (c:=1)
        ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (ae_of_all _ fun S => by rw [Real.norm_eq_abs]; exact hb _)
    apply Integrable.of_bound hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable 1
    filter_upwards [hu] with u hU
    apply le_trans _ (paired_mean hU a).le
    apply norm_integral_le_of_norm_le (paired_int u a)
    refine ae_of_all _ fun S => ?_
    simp only [g,norm_mul,Real.norm_eq_abs,abs_abs,abs_of_pos (paired_pos _ _ _)]
    exact mul_le_of_le_one_left (paired_pos _ _ _).le (hb _)
  have he := (integral_prod g hi).symm.trans (integral_prod_symm g hi)
  apply he.trans
  simp only [g,paired,H,integral_const_mul]

end CLRT.Fisher.Posterior

