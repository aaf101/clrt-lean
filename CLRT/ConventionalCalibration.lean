module

public import CLRT.ConventionalRates
public import CLRT.WhiteningMatrix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-covariance calibration discussed following `thm:rates`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory Matrix
namespace CLRT.Conventional
open Rates FirstOrder

/-- A lower bound for the two-sided threshold, obtained by integrating
the standard Gaussian density over just the two intervals with 1 ≤ |x| ≤ 2. -/
theorem ten_percent_lt : (1/10:ℝ) < alphaZero := by
  have he : Real.exp 2 < 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [show Real.exp 1 < 2.73 by linarith [Real.exp_one_lt_d9],Real.exp_pos 1]
  have hs : Real.sqrt (2*Real.pi) < 13/5 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 13/5)).mpr (by linarith [Real.pi_lt_d2])
  have hp : Real.sqrt (2*Real.pi) * Real.exp 2 < 20 :=
    (mul_lt_mul hs he.le (Real.exp_pos _) (by norm_num)).trans (by norm_num)
  let a := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-2)
  have ha : (1/20:ℝ) < a := by
    unfold a
    rw [Real.exp_neg,← mul_inv,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hp
  have hl : a ≤ (gaussianReal 0 1).real (Icc (-2) (-1)) := by
    rw [Measure.real_def,gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
    have hh := setIntegral_mono_on (integrableOn_const (C := a)
      (s := Icc (-2:ℝ) (-1)) (μ := volume)) (integrable_gaussianPDFReal 0 1).integrableOn
      measurableSet_Icc (by
        intro t ht
        simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [ht.1,ht.2])) (by positivity))
    norm_num [setIntegral_const, Real.volume_real_Icc] at hh
    exact hh
  have htail := hl.trans (measureReal_mono (μ := gaussianReal 0 1) Icc_subset_Iic_self)
  unfold alphaZero
  linarith

theorem five_percent_lt : (1/20:ℝ) < alphaZero :=
  lt_trans (by norm_num) ten_percent_lt

theorem level_five : (1/20:ℝ) ∈ Ioo 0 1 := by norm_num


/-- Reduced-form covariance used in the fixed covariance design. -/
def figureCov : Matrix (Fin 2) (Fin 2) ℝ := !![1,1/2;1/2,1]

/-- A whitening frame with first coordinate equal to the structural shift. -/
def figure : Coordinates :=
  ⟨0, 1, 2/Real.sqrt 3, -(1/Real.sqrt 3),one_ne_zero, by positivity⟩

theorem figure_whitens :
    (Raw.columnMatrix figure)ᵀ * figureCov * Raw.columnMatrix figure = 1 := by
  have h : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Raw.columnMatrix,figure,figureCov,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> linarith

/-- For any admissible choice of frame in this design, the first column
has the form (±1,0). -/
theorem figure_r₁ {C : Coordinates} (h0 : C.β₀ = 0)
    (hB : (Raw.columnMatrix C)ᵀ * figureCov * Raw.columnMatrix C = 1) :
    C.r₁ = 1 ∨ C.r₁ = -1 := by
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hB
  simp [Raw.columnMatrix,h0,figureCov,Matrix.mul_apply,Fin.sum_univ_two] at he
  exact sq_eq_one_iff.mp (by nlinarith)

/-- Mean shift in the second column, with concentration t. -/
def shift (h t : ℝ) := (2*Real.sqrt t-h)/Real.sqrt 3

def path {k : ℕ} (u : Fin k → ℝ) (h t : ℝ) := (h/Real.sqrt t,Real.sqrt t • u)

def jointRadius (h t : ℝ) := Real.sqrt (kmsSignal h t)

theorem path_concentration {k : ℕ} {u : Fin k → ℝ} (hu : colSq u = 1)
    (h : ℝ) {t : ℝ} (ht : 0 ≤ t) : colSq (path u h t).2 = t := by
  simp [path,colSq_smul,Real.sq_sqrt ht,hu]

theorem path_law {k : ℕ} (u : Fin k → ℝ) (h : ℝ) {t : ℝ} (ht : 0 < t) :
    structuralLaw figure k (path u h t) = columnsLaw (h • u) (shift h t • u) := by
  have hp := Real.sqrt_pos.mpr ht
  simp only [structuralLaw,figure,path,smul_smul,sub_zero,one_mul,shift]
  rw [div_mul_cancel₀ _ hp.ne']
  congr 2
  field_simp
  ring

theorem signal_eq (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    h^2 + shift h t ^ 2 = kmsSignal h t := by
  rw [shift,kmsSignal,div_pow,Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  nlinarith [Real.sq_sqrt ht]

theorem radius_sq (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    jointRadius h t ^ 2 = kmsSignal h t := by
  rw [jointRadius, ← signal_eq h ht, Real.sq_sqrt (by positivity)]

theorem jointRadius_top (h : ℝ) : Tendsto (jointRadius h) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (f := kmsSignal h) ?_
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),(kms_scaling h).eventually
    (eventually_gt_nhds (show 1 < (4/3:ℝ) by norm_num))] with t ht hp
  simpa only [id_eq,one_mul] using ((lt_div_iff₀ ht).mp hp).le

theorem shift_top (h : ℝ) : Tendsto (shift h) atTop atTop := by
  unfold shift
  simp only [sub_eq_add_neg, div_eq_mul_inv]
  exact (tendsto_atTop_add_const_right _ (-h)
    (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : 0 < (2:ℝ)))).atTop_mul_const
      (by positivity)

theorem shift_scaling (h : ℝ) :
    Tendsto (fun t => shift h t ^ 2 / t) atTop (𝓝 (4/3)) := by
  have hh := (kms_scaling h).sub (tendsto_id.const_div_atTop (h^2))
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [id_eq, ← signal_eq h ht.le,add_div,add_sub_cancel_left]

end CLRT.Conventional
