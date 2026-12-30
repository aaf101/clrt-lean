module

public import CLRT.CriticalGainAmplitude
public import CLRT.CriticalZero
public import CLRT.ABCGainSide
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder Volterra

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R P : ℝ}

/-- Partition of the angular interval for a fixed radial argument. -/
def gainCut (v η R P : ℝ) := if P < R then v else Real.exp (-η*P)

/-- The normalized gain, including its removable value at zero. -/
def edgeRatio (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (x : ℝ) :=
  if x = 0 then edgeGain ψ φ V else signedGain ψ φ V x / x

/-- The gain before multiplication by the angular power in `eq:ABC`. -/
def gainAngle (ψ φ : Test (Columns k)) (K : ℂ → ℝ → ℝ → ℂ) (V : Fin k → ℝ) (z : ℂ)
    (x : ℝ) := (edgeRatio ψ φ V x : ℂ) * K z (Q V) x

theorem gainCut_mem (hv : 0 < v) (hη : 0 < η) (hR : Real.exp (-η*R) ≤ v)
    (P : ℝ) : gainCut v η R P ∈ Ioc 0 v := by
  unfold gainCut
  split
  · exact ⟨hv,le_rfl⟩
  · rename_i h
    exact ⟨Real.exp_pos _,(Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (not_lt.mp h) (neg_nonpos.mpr hη.le))).trans hR⟩

theorem edgeRatio_mem (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : edgeRatio ψ (clrtLevel n hα).1 V x ∈ Icc 0 (Q V) := by
  rw [edgeRatio]
  split
  · exact edgeGain_mem hf V
  · rename_i h
    have hp := lt_of_le_of_ne hx.1 (Ne.symm h)
    exact ⟨div_nonneg (signedGain_nonneg hf V x) hp.le,
      (div_le_iff₀' hp).mpr ((signedGain_le hf V hx).trans (min_le_left _ _))⟩

theorem edgeRatio_measurable (hf : Rates.feasible C n hα ψ) :
    Measurable (Function.uncurry (edgeRatio ψ (clrtLevel n hα).1)) := by
  unfold Function.uncurry edgeRatio
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((edgeGain_measurable hf).comp measurable_fst)
    ((signedGain_continuous ψ (clrtLevel n hα).1).measurable.div measurable_snd)

theorem edgeRatio_error (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    (hx : x ∈ Ioc (0:ℝ) 1) :
    |edgeRatio ψ (clrtLevel n hα).1 V x - edgeRatio ψ (clrtLevel n hα).1 V 0| ≤
      (2*angleError 1) * x * (1+Q V)^2 := by
  simp [edgeRatio,hx.1.ne']
  exact edgeGain_error_all hf V hx

end CLRT.ABC
