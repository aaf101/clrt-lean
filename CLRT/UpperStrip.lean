module

public import CLRT.UpperStripBand
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper disagreement moments

In Appendix `sec:logproof` split added rejection into a variable-width
strip and its complement. The strip contributes a finite central
exponential moment by Gaussian contraction. Outside it, the cost of
removing the distance to the boundary is absorbed by the difference
between the two exponential rates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Upper
variable {α : ℝ}

theorem weighted_le (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (γ l : ℝ) (p : Columns (n+2)) :
    ‖weighted n hα ψ γ p‖ ≤ strip n α γ l p + loss n hα ψ l p := by
  obtain ⟨h₁,h₂⟩ := positive_mem n hα ψ p
  have hf : 0 ≤ loss n hα ψ l p :=
    mul_nonneg (mul_nonneg h₁ (abs_nonneg _)) (Real.exp_pos _).le
  rw [weighted,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ (Real.exp_pos _).le)]
  rcases h₁.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact add_nonneg (strip_nonneg _ _ _ _ _) hf
  by_cases hw : offset n α p < Real.exp ((γ-l)*colSq p.2/2)
  · refine le_add_of_le_of_nonneg ?_ hf
    rw [strip,ite_eq_left ⟨offset_nonneg n hα ψ p h,hw⟩]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h₂
  refine le_add_of_nonneg_of_le (strip_nonneg _ _ _ _ _) ?_
  rw [loss,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h₁
  have he : Real.exp (γ*colSq p.2/2) =
      Real.exp ((γ-l)*colSq p.2/2) * Real.exp (l*colSq p.2/2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_right ((le_of_not_gt hw).trans (le_abs_self _)) (Real.exp_pos _).le

/-- `sec:logproof`. At every 1<γ<3/2, a uniform bound on the
exponentially weighted boundary loss for 1<l<2 yields a uniform
moment bound for additional rejection. -/
theorem LossBound.weighted {C : Coordinates} {n : ℕ} {hα : α ∈ Ioo (0:ℝ) 1}
    (h : LossBound C n hα) : WeightedBound C n hα := by
  intro γ hγ
  obtain ⟨l,hγl,hl⟩ := exists_between (show 2*γ-1 < 2 by linarith [hγ.2])
  have hr : 2*γ-l < 1 := by linarith only [hγl]
  obtain ⟨B,hB,hb⟩ := h l ⟨by linarith [hγ.1],hl⟩
  have hs := strip_integrable n hα hr
  have hn : 0 ≤ ∫ p, strip n α γ l p ∂columnsLaw 0 0 :=
    integral_nonneg (strip_nonneg _ _ _ _)
  refine ⟨(∫ p, strip n α γ l p ∂columnsLaw 0 0) + B,add_pos_of_nonneg_of_pos hn hB,?_⟩
  intro ψ hψ
  obtain ⟨hi,hu⟩ := hb ψ hψ
  have hm : Measurable (CLRT.Upper.weighted n hα ψ γ) :=
    (positive_measurable n hα ψ).mul (by unfold colSq; fun_prop)
  have hw := (hs.add hi).mono' hm.aestronglyMeasurable (ae_of_all _
    (weighted_le n hα ψ γ l))
  refine ⟨hw,?_⟩
  have he := integral_mono hw (hs.add hi) (fun p =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (weighted_le n hα ψ γ l p)))
  rw [integral_add' hs hi] at he
  exact he.trans (add_le_add_right hu _)

end CLRT.Upper
