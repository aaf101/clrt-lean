module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The annulus bump and critical inverse in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

def bump (x : ℝ) := expNegInvGlue (x-1) * expNegInvGlue (2-x)

theorem bump_pos (h : x ∈ Ioo (1:ℝ) 2) : 0 < bump x :=
  mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr h.1))
    (expNegInvGlue.pos_of_pos (sub_pos.mpr h.2))

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_zero (h : x ∉ Ioo (1:ℝ) 2) : bump x = 0 := by
  rw [bump]
  rcases le_or_gt x 1 with hl|hl
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hl),zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr
      (le_of_not_gt fun hu => h ⟨hl,hu⟩) : 2-x ≤ 0),mul_zero]

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

def taper (L r : ℝ) := smoothTransition (2-r/L)

def L (ν : ℕ) (P : ℝ → ℝ) (x : ℝ) := -(ν:ℝ)*P x - x*deriv P x

def profile (ν : ℕ) (U : ℝ → ℝ) (x : ℝ) :=
  (x^ν)⁻¹ * ∫ v in (0:ℝ)..x, v^(ν-1)*U v

end CLRT.Annulus

