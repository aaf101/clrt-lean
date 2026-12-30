module

public import CLRT.CalDerivativeDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive chi-square density integrals for both partials in `sec:calproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CalDerivative
open Real

open Calibration ProbabilityTheory

variable {n m : ℕ} {c X x y α q : ℝ}


/-- Differentiate in the first argument of the conditional CDF, with
the second draw distributed as ν. -/
def partialMass (n : ℕ) (ν : Measure ℝ) (c X : ℝ) :=
  ∫ d in Ico 0 X, density n (c*(1-d/X)) * (1-d/X) ∂ν

theorem first_partial {ν : Measure ℝ} [IsProbabilityMeasure ν] (P : Law ν)
    (n : ℕ) (hF : ∀ t, P.F t = (chiSqLaw (n+1)).real (Iic t))
    (hc : 0 < c) (hX : 0 < X) :
    HasDerivAt (fun x => M P x X) (partialMass n ν c X) c ∧
      0 < partialMass n ν c X := by
  let F (x d : ℝ) := P.F (x * (1-d/X))
  let G (x d : ℝ) := slope n x (1-d/X)
  have hf (x : ℝ) : AEStronglyMeasurable (F x) ν :=
    (P.continuous.comp (show Continuous (fun d => x * (1-d/X)) by fun_prop)).aestronglyMeasurable
  have hi : Integrable (F c) ν := by
    apply (integrable_const (1:ℝ)).mono' (hf c)
    refine ae_of_all _ fun d => ?_
    unfold F
    rw [hF,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hm : Measurable (G c) := by
    unfold G slope
    exact ((density_meas n).comp (by fun_prop)).mul (by fun_prop)
  obtain ⟨B,hB⟩ := slope_bound n hc
  have hb : ∀ᵐ d ∂ν, ∀ x ∈ Ioo (c/2) (2*c), ‖G x d‖ ≤ B :=
    P.nonneg.mono fun d hd x hx => hB x hx _ (sub_le_self 1 (div_nonneg hd hX.le))
  have hd : ∀ᵐ d ∂ν, ∀ x ∈ Ioo (c/2) (2*c), HasDerivAt (fun x => F x d) (G x d) x := by
    refine ae_of_all _ fun d x hx => ?_
    simp_rw [F,hF]
    exact slope_deriv n (lt_trans (by positivity) hx.1) _
  obtain ⟨hgi,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (Ioo_mem_nhds (by linarith : c/2 < c) (by linarith : c < 2*c))
    (Eventually.of_forall hf) hi hm.aestronglyMeasurable hb (integrable_const B) hd
  have he : partialMass n ν c X = ∫ d, G c d ∂ν := by
    rw [partialMass,←integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [P.nonneg] with d hd'
    by_cases ht : d < X
    · rw [indicator_of_mem (show d ∈ Ico 0 X from ⟨hd',ht⟩)]
      rfl
    rw [indicator_of_notMem (show d ∉ Ico 0 X from fun h => ht h.2)]
    exact (slope_zero n hc (sub_nonpos.mpr ((one_le_div hX).mpr (not_lt.mp ht)))).symm
  rw [he]
  refine ⟨hder, (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun d =>
    slope_nonneg n hc (1-d/X)) hgi).mpr ?_⟩
  apply (P.mass hX).trans_le
  apply measure_mono
  intro d hd'
  have hz : 0 < 1-d/X := sub_pos.mpr ((div_lt_one hX).mpr hd'.2)
  exact (mul_pos (density_pos n (mul_pos hc hz)) hz).ne'


def Mc (n : ℕ) (c X : ℝ) := partialMass 0 (chiSqLaw (n+1)) c X

def MX (n : ℕ) (c X : ℝ) := partialMass n (chiSqLaw 1) X c

theorem partial_c (n : ℕ) (hc : 0 < c) (hX : 0 < X) :
    HasDerivAt (fun x => M (chiCalibration n) x X) (Mc n c X) c ∧ 0 < Mc n c X :=
  first_partial (chiCalibration n) 0 (fun _ => rfl) hc hX

theorem partial_X (n : ℕ) (hc : 0 < c) (hX : 0 < X) :
    HasDerivAt (M (chiCalibration n) c) (MX n c X) X ∧ 0 < MX n c X := by
  obtain ⟨hd,hp⟩ := first_partial (residualCalibration n) n (fun _ => rfl) hX hc
  refine ⟨hd.congr_of_eventuallyEq ?_,hp⟩
  filter_upwards [Ioi_mem_nhds hX] with x hx
  exact M_swap n hc hx

end CLRT.CalDerivative
