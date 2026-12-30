module

public import CLRT.AnnulusHullBundle
public import CLRT.AnnulusExpand
public import CLRT.RateThreshold
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual finite annulus construction in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

/-- `sec:rapid`, F.1–F.2. At all levels up to and including the threshold,
finite positive radial weights attain the stated approximation. Their
lower slope is given by `Profiles.central_gap`. -/
theorem finite_profiles (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) {J : ℕ} (hJ : 2 ≤ J) :
    ∃ (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ), Profiles J S f U ∧
      Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B x w)
        (fun B x w => if α = alphaZero then w * assembled J U B x else 0) := by
  have hz : 1 ≤ zStar hα := by
    apply (sq_le_sq₀ zero_le_one (zStar_spec hα).1.le).mp
    rw [one_pow]
    exact not_lt.mp (fun h => ht.not_gt ((threshold_regimes hα).2.2.mpr h))
  have he : α = alphaZero ↔ zStar hα = 1 := by
    rw [(threshold_regimes hα).2.1]
    constructor
    · intro hh
      exact (sq_eq_sq₀ (zStar_spec hα).1.le zero_le_one).mp (by rw [one_pow,hh])
    intro hh
    rw [hh,one_pow]
  simp only [he]
  exact clipped_profiles n hα hz hJ (Expansion.expansion n hα J)

end CLRT.Annulus
