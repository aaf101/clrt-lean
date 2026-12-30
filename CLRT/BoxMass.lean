module

public import CLRT.BoxMassProduct
public import CLRT.BoxMassChi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative null mass for the transfers of Appendix C

A common, q-independent lower bound on both standardized slice masses
suffices. Keeping only the positive Gaussian branch is harmless. Two
chi-square marginals contribute the leading entropy cost, while all
three interval widths and the fixed constants use up the remaining slack.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Scale

private theorem exp_room {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∀ᶠ A : ℝ in atTop, Real.exp (-(η*A^2)) ≤ b/(4*A^2) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop 1 η hη).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop (4/b))]
    with A hA h
  simp only [Function.comp_apply,Real.rpow_one] at h
  rw [Real.exp_neg,← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ hb (by positivity)] at h
  linarith only [h]

private def shellCost (η A : ℝ) :=
  Real.exp (-(4*η)*A^2) * Real.exp (-(η*A^2)) * Real.exp (-((1+η)*A^2/2))

private def sliceCost (η A : ℝ) :=
  (Real.exp (-(4*η)*A^2) * Real.exp (-(η*A^2))) * shellCost η A

private theorem shell_bound (n : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ A : ℝ in atTop, let r := Real.exp (-(4*η)*A^2)
                      ∀ a : ℝ, 1 ≤ a → a+r ≤ (1+η)*A^2 →
                        shellCost η A ≤ (chiSqLaw (n+1)).real (Ioc a (a+r)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),exp_room hη (ballConstant_pos n)] with A hA h
  intro r a ha hu
  have ht := h.trans (div_le_div_of_nonneg_left (ballConstant_pos n).le
    (show 0 < 2*((1+η)*A^2) by positivity) (by
      linarith [mul_le_mul_of_nonneg_right hη'.le (sq_nonneg A)]))
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (Real.exp_pos _).le) (chi_shell_mass n ha (Real.exp_pos _) hu)


private theorem slice_bound (n : ℕ) (C : ℝ) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ A : ℝ in atTop, let r := Real.exp (-(4*η)*A^2)
                      ∀ a d : ℝ, 0 ≤ a → a+r ≤ C → 1 ≤ d → d+r ≤ (1+η)*A^2 →
                        sliceCost η A ≤ cellSlice n a d r := by
  have hg := gaussianPDFReal_pos 0 1 C one_ne_zero
  filter_upwards [eventually_ge_atTop (1:ℝ), exp_room hη hg, shell_bound n hη hη']
    with A hA h hs
  intro r a d ha hc hd hu
  have ht := h.trans (div_le_self hg.le (by nlinarith : 1 ≤ 4*A^2))
  have hb := (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans
    (folded_mass ha (Real.exp_pos (-(4*η)*A^2)) hc)
  exact mul_le_mul hb (hs d hd hu) (by unfold shellCost; positivity) measureReal_nonneg

private theorem cost_bound {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hgap : 1+32*η < 1/(2*τ)) (A : ℝ) :
    Real.exp ((-1/(2*τ)+2*η)*A^2) ≤ shellCost η A * sliceCost η A := by
  have hh : -1/(2*τ) ≤ -(1+18*η) := by
    rw [div_le_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hgap
    nlinarith [mul_pos hη hτ]
  unfold sliceCost shellCost
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg A)]


/-- Appendix C, `eq:swap`. For all sufficiently large A, any pair of
free cells with a common q interval and opposite decisions admits a
balanced transfer of the required mass. The threshold is uniform in all
five lower endpoints. -/
theorem box_swap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ C : ℝ) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hη' : η < 1) (hgap : 1+32*η < 1/(2*τ)) :
    ∀ᶠ A : ℝ in atTop,
      let r := Real.exp (-(4*η)*A^2)
      ∀ q a d a' d' : ℝ, 1 ≤ q → q+r ≤ (1+η)*A^2 →
        0 ≤ a → a+r ≤ C → 1 ≤ d → d+r ≤ (1+η)*A^2 →
        0 ≤ a' → a'+r ≤ C → 1 ≤ d' → d'+r ≤ (1+η)*A^2 →
        (∀ x ∈ cell q a d r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 0) →
        (∀ x ∈ cell q a' d' r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 1) →
        ∃ S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα),
          Real.exp ((-1/(2*τ)+2*η)*A^2) ≤ (∫ x, S.add.reject x ∂centralData (n+2)) ∧
          (∀ x, S.add.reject x ≠ 0 → x ∈ cell q a d r) ∧
          (∀ x, S.remove.reject x ≠ 0 → x ∈ cell q a' d' r) := by
  filter_upwards [shell_bound (n+1) hη hη',slice_bound n C hη hη'] with A hq' hs
  intro r q a d a' d' hq hqr ha hc hd hdr ha' hc' hd' hdr' hu hv
  have hM : 0 < sliceCost η A := by unfold sliceCost shellCost; positivity
  obtain ⟨S,he,h⟩ := cell_swap n hα ξ (zero_lt_one.trans_le hq) hM (hs a d ha hc hd hdr)
    (hs a' d' ha' hc' hd' hdr') hu hv
  exact ⟨S,(cost_bound hτ hη hgap A).trans
    ((mul_le_mul_of_nonneg_right (hq' q hq hqr) hM.le).trans_eq he.symm),h⟩

end CLRT.Scale

