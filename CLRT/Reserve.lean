module

public import CLRT.ReserveConditional
public import CLRT.ReserveShell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An invariant lower bound at high significance levels for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve
open Conditional

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {α ε L q δ c C B : ℝ}

variable {E : ℝ} {p u : ℝ × ℝ}

private theorem from_integrals (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hL : 2 ≤ L) (hs : CondSimilar α (asTest (rule n hα ε hL) (n+2)))
    (hc : 0 < c)
    (hf : ∀ a b : ℝ, 0<a → 0≤b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let g := ∫ T, conditional n α ε L a b (Real.sqrt (colSq T)) ∂gaussian (b • u)
      0<g ∧ (a≤3*b → c*a^2*Real.cosh (a*zStar hα)/(1+b)^4 ≤ g)) :
    High.Reserve n hα := by
  refine ⟨rule n hα ε hL,rule_binary n hα ε hL,hs,?_,c,hc,?_⟩
  · intro a b u hu ha
    rw [← meanPower_abs _ a b hu, ← meanPower_abs _ a b hu,← sub_pos,
      power_formula n hα ε hL _ _ u hu]
    exact mul_pos (Real.exp_pos _) (hf _ _ (abs_pos.mpr ha) (abs_nonneg b) u hu).1
  · intro a b ha hb hab u hu
    rcases ha.eq_or_lt with he|ha
    · subst a
      have h₀ := condSimilar_null hs (b • u)
      have h₁ := condSimilar_null (known_clrt_condSimilar n hα) (b • u)
      simp only [meanPower,zero_smul,zero_pow two_ne_zero,mul_zero,zero_mul,zero_div]
      exact sub_nonneg.mpr (h₁.trans h₀.symm).le
    rw [power_formula n hα ε hL _ _ u hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf a b ha hb u hu).2 hab)
      (Real.exp_pos _).le)
    exact le_of_eq (by ring)


/-- Appendix `sec:invariant`, `eq:reserve`. A single binary invariant
rule has strictly greater power at every identified alternative and the
uniform cone bound. The construction transfers matched conditional null
mass between two separated subsets of [1,2] and uses a secant comparison
in place of differentiating a recalibrated intercept. -/
theorem invariant_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : alphaZero < α) : High.Reserve n hα := by
  obtain ⟨ε,η,c,M,hη,hc,hM,hcond⟩ := conditional_bounds n hα ht
  obtain ⟨B,hB⟩ := shell n hη (zStar_spec hα).1 hc hM
  obtain ⟨L,⟨hL,hs,h₁,h₂,h₃⟩,hl⟩ := (hcond.and (eventually_ge_atTop B)).exists
  obtain ⟨C,hC,hf⟩ := hB L hl (conditional n α ε L) (conditional_integrable n hα ε hL)
    (fun a b _ => conditional_inactive n α ε a b) h₁ h₂ h₃
  exact from_integrals n hα hL hs hC hf

end CLRT.Reserve
