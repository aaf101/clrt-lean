module
public import CLRT.AnnulusRapidBand
public import CLRT.AnnulusQApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Uniform rapid decay on the smaller annulus (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

private theorem covered (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Covered C n hα := by
  by_cases he : α = alphaZero
  · intro J N hJ A ha hr
    obtain ⟨P,_,hP,h⟩ := Critical.Q_approximation n J N hα he (by omega) ha hr
    let M := n+N+5
    have hM : 1 ≤ M := by unfold M; omega
    filter_upwards [h,Tail.Q_tapered_exterior n hα N M hM hP,
      eventually_ge_atTop (1:ℝ)] with B hh ho hb
    have hu : B ≤ B^M := by simpa using pow_le_pow_right₀ hb hM
    refine ⟨_,_,Q_component C hα hh.1 (show 3*B ≤ 4*B^M by linarith) hh.2.1 hh.2.2 ?_⟩
    exact ho _ (core_measurable _ _ _).compl (fun _ hp => exterior_condition hp)
  exact covered_below C n hα he

/-- `sec:rapid`, Appendix F.4. At every level through the threshold one
scale works for every feasible rule, with no symmetry restriction. -/
theorem band_rapid (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      (∫ p in band (n+2) B, |delta ψ (clrtLevel n hα).1 p| ∂reference (n+2)) ≤ 1/B^N :=
  rapid_band_of_covered ht (covered C n hα) N

end CLRT.Annulus
