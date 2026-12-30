module

public import CLRT.PlugScatterLaw
public import CLRT.LaplaceChi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Central scatter and projected Gram densities in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

def gammaNorm (s : ℝ) := (1/2 : ℝ)^s / Real.Gamma s

def constant (k : ℕ) :=
  gammaNorm ((k:ℝ)/2) * ((√(2*Real.pi))⁻¹ * gammaNorm (((k:ℝ)-1)/2))

def wishart (k : ℕ) (S : Mat) :=
  constant k * det S ^ (((k:ℝ)-3)/2) * exp (-(S.1+S.2.2)/2)

def wishartLaw (k : ℕ) : Measure Mat :=
  (volume.restrict pd).withDensity (fun S => ENNReal.ofReal (wishart k S))

def betaWeight (k m : ℕ) (K : Mat) :=
  constant k * constant m / constant (k+m) * det K ^ (((k:ℝ)-3)/2) *
    det (Id2-K) ^ (((m:ℝ)-3)/2)

def betaLaw (k m : ℕ) : Measure Mat :=
  (volume.restrict domain).withDensity (fun K => ENNReal.ofReal (betaWeight k m K))

theorem constant_pos (hk : 2 ≤ k) : 0 < constant k := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp (s : ℝ) (hs : 0 < s) : 0 < gammaNorm s :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos hs)
  exact mul_pos (hp _ (by linarith))
    (mul_pos (by have := Real.pi_pos; positivity) (hp _ (by linarith)))


theorem wishart_pos (hk : 2 ≤ k) (hS : S ∈ pd) : 0 < wishart k S :=
  mul_pos (mul_pos (constant_pos hk) (rpow_pos_of_pos hS.2 _)) (exp_pos _)

theorem betaWeight_pos (hk : 2 ≤ k) (hm : 2 ≤ m) (hK : K ∈ domain) :
    0 < betaWeight k m K :=
  mul_pos (mul_pos (div_pos (mul_pos (constant_pos hk) (constant_pos hm))
    (constant_pos (by omega))) (rpow_pos_of_pos hK.1.2 _)) (rpow_pos_of_pos hK.2.2 _)

theorem wishart_measurable (k : ℕ) : Measurable (wishart k) := by
  unfold wishart det
  fun_prop

theorem betaWeight_measurable (k m : ℕ) : Measurable (betaWeight k m) := by
  unfold betaWeight det
  fun_prop


theorem betaWeight_continuous (k m : ℕ) : ContinuousOn (betaWeight k m) domain := by
  intro K hK
  apply ContinuousAt.continuousWithinAt
  have h₁ : ContinuousAt det K := by unfold det; fun_prop
  have h₂ : ContinuousAt (fun X : Mat => det (Id2-X)) K := by unfold det; fun_prop
  exact (continuousAt_const.mul (h₁.rpow_const (Or.inl hK.1.2.ne'))).mul
    (h₂.rpow_const (Or.inl hK.2.2.ne'))

end CLRT.Plug
