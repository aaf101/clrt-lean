module

public import CLRT.OracleAngularLimit
public import CLRT.OracleDerivative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Oracle
open Conditional (gaussian)
open FirstOrder
variable {k : ℕ}

/-- Appendix `sec:dirproof`. The squared length of a centered Gaussian
column has finite expectation. -/
theorem colSq_integrable (k : ℕ) :
    Integrable colSq (gaussian (0 : Fin k → ℝ)) :=
  (Scale.chi_id_integrable k).comp_measurable (by unfold colSq; fun_prop)

private theorem shift_bound (u s : Fin k → ℝ) (a : ℝ) (hu : colSq u = 1) :
    colSq (a • u + s) ≤ 2*a^2 + 2*colSq s := by
  have h : 0 ≤ colSq (fitColumn u s a (-1)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : a • u + s = fitColumn u s a 1 := by
    funext i
    simp [fitColumn]
  rw [he,fitColumn_sq,hu]
  rw [fitColumn_sq,hu] at h
  linarith only [h]

private theorem good_difference {q b z w a ρ s K D : ℝ}
    (hq : b^2/4 ≤ q) (hρ : ρ ≤ 1) (hl : b^2 * (1-ρ) ≤ 4*s)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (he : q * |z-w| ≤ K*(1+D)) :
    b^2 * |miss z (a*ρ) - miss w a| ≤ 8*K*(1+D) + 8*|a| * s := by
  have h₁ := mul_le_mul_of_nonneg_right hq (abs_nonneg (z-w))
  have h₂ := mul_le_mul_of_nonneg_left hl (abs_nonneg a)
  refine (mul_le_mul_of_nonneg_left (miss_lipschitz hz hw (a*ρ) a) (sq_nonneg b)).trans ?_
  rw [show a*ρ-a = a*(ρ-1) by ring,abs_mul,abs_of_nonpos (sub_nonpos.mpr hρ)]
  linarith only [h₁,h₂,he]

private theorem bad_difference {b s : ℝ} (h : b^2/16 ≤ s) (z w v a : ℝ) :
    b^2 * |miss z v - miss w a| ≤ 16*s := by
  rw [miss_eq_prob,miss_eq_prob]
  refine (mul_le_of_le_one_right (sq_nonneg b) (abs_sub_le_iff.mpr ⟨?_,?_⟩)).trans
    (by linarith only [h])
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  · exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

/-- Appendix `sec:dirproof`. The scaled difference of conditional normal
probabilities admits one integrable bound for every nonzero b. Away from
the good event the bound uses only the squared second-column noise. -/
theorem majorant (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (a : ℝ) (r : ℝ → ℝ → ℝ) (hr : ∀ q d, 0 ≤ r q d)
    {K : ℝ} (hK : 0 < K)
    (he : ∀ q d : ℝ, 0 < q → 0 ≤ d → q * |r q d - zStar hα| ≤ K*(1+d)) :
    ∃ g : Columns (n+2) → ℝ, Integrable g (columnsLaw 0 0) ∧ ∀ b : ℝ, b ≠ 0 →
      ∀ p : Columns (n+2),
        let T := b • u + p.2
        let d := perp (lineUnit T) (a • u + p.1)
        ‖b^2 * (miss (r (colSq T) d) (a * cosLine u T) - miss (zStar hα) a)‖ ≤ g p := by
  refine ⟨fun p => 8*K*(1+(2*a^2 + 2*colSq p.1)) + (8*|a| + 16) * colSq p.2,?_,?_⟩
  · have hi := colSq_integrable (n+2)
    have h₁ := (hi.comp_fst (gaussian (0 : Fin (n+2) → ℝ))).const_mul 2
    have h₂ := (hi.comp_snd (gaussian (0 : Fin (n+2) → ℝ))).const_mul (8*|a| + 16)
    exact (((integrable_const (1:ℝ)).add
      ((integrable_const (2*a^2)).add h₁)).const_mul (8*K)).add h₂
  intro b hb p T d
  have ht : 0 ≤ colSq p.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg b)]
  by_cases h : colSq p.2 ≤ b^2/16
  · obtain ⟨hq,_,hρ,hl⟩ := angle_control b hb u p.2 hu h
    have hp : 0 < colSq T := lt_of_lt_of_le (by positivity) hq
    have hd : d ∈ Icc 0 (colSq (a • u + p.1)) :=
      perp_mem _ _ (lineUnit_unit T hp)
    have hd' := hd.2.trans (shift_bound u p.1 a hu)
    have he' := (he _ _ hp hd.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hd' 1) hK.le)
    refine (good_difference (a := a) hq hρ hl (hr _ _) (zStar_spec hα).1.le he').trans ?_
    linarith only [ht]
  · refine (bad_difference (le_of_not_ge h) _ _ _ _).trans ?_
    have hs : 0 ≤ colSq p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only
    rw [add_mul (8*|a|),← add_assoc]
    exact le_add_of_nonneg_left (by positivity)

end CLRT.Oracle
