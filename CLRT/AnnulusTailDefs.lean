module
public import CLRT.AnnulusHullRadial
public import CLRT.AnnulusBoundary
public import CLRT.UpperStripMoment
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all CLRT.AnnulusWeights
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

/-- The total error available from one component and its subtracted value. -/
def cost (K : Columns (n+2) → ℝ) (α : ℝ) (p : Columns (n+2)) :=
  |average K p| + |reduced K (strength p.2) (knownCritical n α (colSq p.2)) 0|

def radial (W : ℝ → ℝ) (m : ℕ) (T : Fin k → ℝ) := W (strength T) * strength T ^ m

def noise (W : ℝ → ℝ) (m : ℕ) (T : Fin k → ℝ) :=
  ∫ Z, radial W m (T+Z) * exp (colSq Z/8) ∂gaussian 0

def size (S : Fin k → ℝ) := exp ((3/4)*colSq S/2)

def mass (W : ℝ → ℝ) (m : ℕ) (p : Columns k) :=
  size p.1 * noise W m p.2

structure Envelope (K : Columns (n+2) → ℝ) (A : ℝ) (W : ℝ → ℝ) (m : ℕ) : Prop where
  symmetric : SymmetricKernel K
  weight : RadialWeight W
  pos : 0 < A
  bound : ∀ S T, ‖K (S,T)‖ ≤ A * exp (colSq S/4) * radial W m T

theorem tilted_env (n : ℕ) (a : ℝ) (hW : RadialWeight W) :
    Envelope (n := n) (tilted a W) (exp (a^2)) W 0 := by
  refine ⟨tilted_symmetric hW.meas a,hW,exp_pos _,?_⟩
  intro S T
  dsimp only [tilted]
  rw [radial,pow_zero,mul_one,norm_mul,Real.norm_of_nonneg (hW.nonneg (strength T) (sqrt_nonneg _)),
    mul_comm (W _)]
  exact mul_le_mul_of_nonneg_right (ratio_majorant a T S) (hW.nonneg (strength T) (sqrt_nonneg _))

theorem quadratic_env (n : ℕ) (hW : RadialWeight W) :
    Envelope (n := n) (quadratic W) 5 W 2 := by
  refine ⟨quadratic_symmetric hW.meas,hW,by norm_num,?_⟩
  intro S T
  have h : colDot T S ^ 2 ≤ colSq T * colSq S :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ T S
  have hv : 0 ≤ colSq T := by rw [← strength_sq]; positivity
  have hx : 0 ≤ colSq S := by rw [← strength_sq]; positivity
  have h₁ : |colDot T S ^ 2 - colSq T| ≤ (colSq S + 1) * colSq T := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hv hx,sq_nonneg (colDot T S)]
  have h₂ : colSq S + 1 ≤ 5 * exp (colSq S/4) := by
    linarith only [add_one_le_exp (colSq S/4),hx]
  dsimp only [quadratic]
  rw [radial,norm_mul,Real.norm_of_nonneg (hW.nonneg (strength T) (sqrt_nonneg _)),
    Real.norm_eq_abs,strength_sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right h₂ hv))
    (hW.nonneg (strength T) (sqrt_nonneg _))

theorem cost_meas {K : Columns (n+2) → ℝ} (h : SymmetricKernel K)
    (hα : α ∈ Ioo (0:ℝ) 1) : Measurable (cost K α) := by
  have hA : Measurable (average K) :=
    (h.meas.comp (show Measurable (fun p : Columns (n+2) × (Fin (n+2) → ℝ) =>
      (p.1.1,p.1.2+p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun p : Columns (n+2) => colSq p.2) := by unfold colSq; fun_prop
  have hh (i : Fin (n+2)) : Measurable (fun t : ℝ => (Pi.single i t : Fin (n+2) → ℝ)) := by
    apply Measurable.of_eval
    intro j
    simp only [Pi.single_apply]
    split_ifs <;> fun_prop
  have ht := (knownCritical_measurable n hα).comp hm
  have hh' := hA.comp ((((hh 0).comp ht.sqrt).add
    (measurable_const (a := (Pi.single 1 (√(0:ℝ)) : Fin (n+2) → ℝ)))).prodMk
    ((hh 0).comp hm.sqrt))
  unfold cost reduced plane strength
  simpa only [Real.norm_eq_abs,Function.comp_apply,Pi.add_def] using hA.norm.add hh'.norm

theorem radial_integrable (k : ℕ) (hW : RadialWeight W) (m : ℕ) :
    Integrable (radial (k := k) W m) := radial_int k hW m

theorem radial_nonneg (hW : RadialWeight W) (m : ℕ) (T : Fin k → ℝ) :
    0 ≤ radial W m T :=
  mul_nonneg (hW.nonneg (strength T) (sqrt_nonneg _)) (pow_nonneg (sqrt_nonneg _) m)

theorem radial_bounded (hW : RadialWeight W) (m : ℕ) :
    ∃ C : ℝ, ∀ T : Fin k → ℝ, radial W m T ≤ C := by
  obtain ⟨R,hR⟩ := hW.support
  obtain ⟨M,hM⟩ := hW.bound
  have hm : 0 ≤ M := (hW.nonneg 0 le_rfl).trans (hM 0 le_rfl)
  refine ⟨M * |R|^m,?_⟩
  intro T
  have hs : 0 ≤ strength T := sqrt_nonneg _
  rcases le_or_gt (strength T) R with hr|hr
  · exact mul_le_mul (hM _ hs) (pow_le_pow_left₀ hs (hr.trans (le_abs_self _)) _)
      (pow_nonneg hs _) hm
  rw [radial,hR _ hr,zero_mul]
  positivity

theorem radial_meas (k : ℕ) (hW : RadialWeight W) (m : ℕ) :
    Measurable (radial (k := k) W m) := by
  have := hW.meas
  unfold radial strength colSq
  fun_prop

theorem noise_weight (k : ℕ) : Integrable (fun z : Fin k → ℝ => exp (colSq z/8))
    (gaussian 0) := by
  convert Upper.central_integrable k (show (1/4:ℝ) < 1 by norm_num) using 1
  ext
  ring_nf

theorem noise_sliced (hW : RadialWeight W) (m : ℕ) (T : Fin k → ℝ) :
    Integrable (fun z => radial W m (T+z) * exp (colSq z/8)) (gaussian 0) := by
  obtain ⟨C,hC⟩ := radial_bounded (k := k) hW m
  apply (noise_weight k).bdd_mul (c := C)
    ((radial_meas k hW m).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  exact (Real.norm_of_nonneg (radial_nonneg hW m (T+z))).trans_le (hC _)

theorem noise_nonneg (hW : RadialWeight W) (m : ℕ) (T : Fin k → ℝ) :
    0 ≤ noise W m T :=
  integral_nonneg fun z => mul_nonneg (radial_nonneg hW m (T+z)) (exp_pos _).le

end CLRT.Annulus.Tail

