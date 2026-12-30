module

public import CLRT.MovingReserveConditional
public import CLRT.MovingShell
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional bounds and validity for the matched strips for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Conditional

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

/-- A moving residual transfer for the outer cone in `sec:angular`.
For arbitrarily late activation the loss inside the cone is bounded by
an arbitrarily small fixed fraction of the invariant reserve. -/
theorem invariant_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α)
    {Q δ : ℝ} (hQ : 0<Q) (hδ : 0<δ) :
    ∀ᶠ L : ℝ in atTop, ∃ (ψ : Test Data) (C : ℝ),
      ψ.Binary ∧ CondSimilar α (asTest ψ (n+2)) ∧
      (∀ p : Data, Real.sqrt p.1.1 < L → ψ.reject p = (knownRule n hα).reject p) ∧
      0<C ∧ ∀ a b : ℝ, 0<a → 0≤b → ∀ u : Fin (n+2) → ℝ, colSq u=1 →
        let g := meanPower ψ a b u - meanPower (knownRule n hα) a b u
        (a≤3*b → -(δ*a^2*Real.exp (-(a^2)/2)/(1+b)^4) ≤ g) ∧
        (3*b≤a → C*a^2*Real.exp (-(a^2)/2+Q*a) ≤ g) := by
  let D := 20*(Q+2)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨ε,η,c,M,hη,hc,hM,hcond⟩ := conditional_bounds n hα ht hD
  filter_upwards [hcond,shell n hη hQ (D:=D) le_rfl hc hM hδ] with L hl h
  obtain ⟨hL,hs,h₁,h₂,h₃⟩ := hl
  obtain ⟨C,hC,hf⟩ := h (conditional n α ε D L) (conditional_integrable n hα ε hL)
    (fun a b _ => conditional_inactive n α ε D a b) h₁ h₂ h₃
  refine ⟨rule n hα ε hL,C,rule_binary n hα ε hL,hs,?_,hC,?_⟩
  · intro p hp
    simp [rule,change,hp.not_ge]
  intro a b ha hb u hu
  dsimp only
  rw [power_formula n hα ε hL _ _ u hu]
  constructor
  · intro hab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf a b ha hb u hu).1 hab)
      (Real.exp_pos _).le)
    exact le_of_eq (by ring)
  · intro hab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf a b ha hb u hu).2 hab)
      (Real.exp_pos _).le)
    exact le_of_eq (by rw [Real.exp_add];ring)

end CLRT.MovingReserve
