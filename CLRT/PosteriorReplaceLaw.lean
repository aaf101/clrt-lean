module
public import CLRT.PosteriorReplaceTail
import all CLRT.PosteriorMoments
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

def law (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) : Measure (Fin k → ℝ) :=
  ENNReal.ofReal ((mass b n f)⁻¹) •
    (directions k).withDensity (fun u => ENNReal.ofReal (q b n f u))

theorem law_unit (j : Fin k) (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :
    ∀ᵐ u ∂law b n f, colSq u = 1 :=
  ((withDensity_absolutelyContinuous (directions k) _).smul_left _).ae_le (directions_unit j)

theorem law_prob (j : Fin k) (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (hp : 0 < mass b n f) : IsProbabilityMeasure (law b n f) := by
  constructor
  rw [law,smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal (q_int hn hl hm j b)
      (ae_of_all _ (q_nonneg b n f)),← ENNReal.ofReal_mul (inv_pos.mpr hp).le,
    show (∫ u, q b n f u ∂directions k) = mass b n f from rfl,
    inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem law_integral (n : Fin k → ℝ) (b : ℝ) (hm : Measurable f) (g : (Fin k → ℝ) → ℝ) :
    (∫ u, g u ∂law b n f) = (∫ u, g u * q b n f u ∂directions k) / mass b n f := by
  have hq : Measurable (q b n f) := by unfold q weight colDot; fun_prop
  have hp : 0 ≤ mass b n f := integral_nonneg (q_nonneg _ _ _)
  rw [law,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp),smul_eq_mul,inv_mul_eq_div]
  simp only [ENNReal.toReal_ofReal (q_nonneg _ _ _ _),smul_eq_mul,mul_comm (q _ _ _ _)]

variable {μ : Measure (Fin k → ℝ)}

def meanDir (μ : Measure (Fin k → ℝ)) (j : Fin k) := ∫ u, u j ∂μ

def tang (μ : Measure (Fin k → ℝ)) (n : Fin k → ℝ) :=
  strength (tangential n (meanDir μ))

def second (μ : Measure (Fin k → ℝ)) (n : Fin k → ℝ) := ∫ u, chordSq n u ∂μ

theorem law_tang (n : Fin k → ℝ) (b : ℝ) (hm : Measurable f) :
    tang (law b n f) n = D b n f := by
  have hp : 0 ≤ mass b n f := integral_nonneg (q_nonneg _ _ _)
  have he : meanDir (law b n f) = (mass b n f)⁻¹ • first b n f := by
    funext i
    rw [meanDir,law_integral n b hm,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,first]
  have ha (x : Fin k → ℝ) (r : ℝ) : tangential n (r • x) = r • tangential n x := by
    have hd : colDot n (r • x) = r * colDot n x := by
      simpa [colDot] using dot_add 0 x n r
    rw [tangential,hd,tangential,smul_add,smul_smul,mul_neg]
  rw [tang,he,ha,D,strength,colSq_smul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hp),inv_mul_eq_div]
  rfl

theorem law_second (n : Fin k → ℝ) (b : ℝ) (hm : Measurable f) :
    second (law b n f) n = V₂ b n f :=
  law_integral n b hm (chordSq n)

theorem law_out (n : Fin k → ℝ) (b δ : ℝ) (hm : Measurable f) :
    (∫ u, out δ n u ∂law b n f) = q₀ δ b n f :=
  law_integral n b hm (out δ n)

theorem cs (x y : Fin k → ℝ) : |colDot x y| ≤ strength x * strength y := by
  have he : colDot x y = inner ℝ (toLp 2 x : Vec k) (toLp 2 y) := by
    simp [PiLp.inner_apply,colDot,mul_comm]
  rw [he,← show ‖(toLp 2 x : Vec k)‖ = strength x from vec_norm x,
    ← show ‖(toLp 2 y : Vec k)‖ = strength y from vec_norm y]
  exact abs_real_inner_le_norm _ _

theorem unit_strength (hu : colSq u = 1) : strength u = 1 := by simp [strength,hu]

theorem dot_mean [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (x : Fin k → ℝ) : colDot x (meanDir μ) = ∫ u, colDot x u ∂μ := by
  have hi (i : Fin k) : Integrable (fun u => u i) μ := by
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
    filter_upwards [hu] with u h
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (Favor.coordinate_mem h i)
  simp only [colDot,meanDir,integral_finsetSum _ (fun i _ => (hi i).const_mul (x i)),
    integral_const_mul]

theorem unit_dot_int [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (x : Fin k → ℝ) : Integrable (colDot x) μ := by
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold colDot; fun_prop) (strength x)
  filter_upwards [hu] with u h
  rw [Real.norm_eq_abs]
  exact (cs x u).trans_eq (by rw [unit_strength h,mul_one])

theorem chord_int [IsProbabilityMeasure μ] (hn : colSq n = 1)
    (hu : ∀ᵐ u ∂μ, colSq u = 1) : Integrable (chordSq n) μ := by
  apply Integrable.of_bound (by unfold chordSq colSq; fun_prop) 4
  filter_upwards [hu] with u h
  rw [Real.norm_of_nonneg (chord_bounds hn h).1]
  exact (chord_bounds hn h).2

theorem chord_dot (hn : colSq n = 1) (hu : colSq u = 1) :
    chordSq n u = 2-2*colDot n u := by
  rw [chordSq,← dot_self,show u-n = u + (-1:ℝ) • n by simp [sub_eq_add_neg],
    dot_add,dot_flip,dot_add,dot_self,hu,dot_flip u n,dot_flip (u+_),dot_add,dot_self,hn]
  ring

/-- The radial component of the mean displacement is exactly −V₂/2. -/
theorem radial [IsProbabilityMeasure μ] (hn : colSq n = 1)
    (hu : ∀ᵐ u ∂μ, colSq u = 1) :
    colDot n (meanDir μ) - 1 = -(second μ n)/2 := by
  have he : second μ n = ∫ u, (2 - 2*colDot n u) ∂μ :=
    integral_congr_ae (hu.mono fun _ h => chord_dot hn h)
  rw [he,integral_sub (integrable_const _) ((unit_dot_int hu n).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,dot_mean hu]
  ring

end CLRT.Fisher.Posterior

