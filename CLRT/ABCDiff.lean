module

public import CLRT.ABCDiffStats
public import CLRT.ABCGainFactor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Absolute convergence of the signed kernel differences in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Kummer
namespace CLRT.ABC

variable {k : ℕ} {D v L B : ℝ} {s ω : ℂ} {w : ℕ → ℝ → ℂ}
  {y₁ d₁ y₂ d₂ : Columns k → ℝ}

/-- The two evaluations have the same angular endpoint. Subtracting it
in each term gives the linear factor needed for the joint integral. -/
theorem diffTerm_integrable (ψ φ : Test (Columns k)) (hD : D ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hL : L ∈ Ioo D 1) (hs : -1 < s.re) (hω : 0 < ω.re)
    (hA : ContinuousOn (fun p : ℝ × ℝ => amplitude s (fun m => w m p.1) p.2)
      (Icc 0 D ×ˢ Icc 0 v)) (h₁ : Stats B y₁ d₁) (h₂ : Stats B y₂ d₂) :
    Integrable (diffTerm ψ φ s L ω w y₁ d₁ y₂ d₂) (joint D v (columnsLaw 0 0)) := by
  let g (p : ℝ × ℝ × Columns k) :=
    (↑(ψ.reject p.2.2 - φ.reject p.2.2):ℂ) *
      (J ((L:ℂ)-p.1) (colSq p.2.2.2) (y₁ p.2.2) (d₁ p.2.2) p.2.1 -
        J ((L:ℂ)-p.1) (colSq p.2.2.2) (y₂ p.2.2) (d₂ p.2.2) p.2.1)
  have hm : Measurable g :=
    (Complex.measurable_ofReal.comp ((ψ.measurable.sub φ.measurable).comp
      (measurable_snd.comp measurable_snd))).mul ((h₁.J_measurable L).sub (h₂.J_measurable L))
  let A := (1+|B|)^2 * Real.exp (L*B/2)
  have hi := (poly_exp_cols_integrable (k := k) hL.2 2).const_mul (2*A)
  have hf : diffTerm ψ φ s L ω w y₁ d₁ y₂ d₂ =
      fun p => factor s ω w p.1 p.2.1 * g p := by
    funext p
    exact mul_assoc _ _ _
  rw [hf]
  apply factor_integrable hD hv hs hω hA hm hi
  intro ξ hξ x hx u
  have hξ' : ξ ∈ Icc 0 L := ⟨hξ.1.le,hξ.2.trans hL.1.le⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hv.2.le⟩
  dsimp only [g]
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ u)).trans ?_
  have hb := h₂.J_bound hL.2 hξ' hx' u
  rw [norm_sub_rev] at hb
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁.J_bound hL.2 hξ' hx' u) hb)).trans_eq ?_
  unfold A
  ring

end CLRT.ABC
