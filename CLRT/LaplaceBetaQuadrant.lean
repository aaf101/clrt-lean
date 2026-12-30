module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The beta–gamma change of coordinates on the positive quadrant

Shear the two gamma variables to the first variable and the sum.
For each fixed positive sum r rescale the remaining interval by r.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Laplace

variable {F : ℝ → ℝ → ℝ}

private theorem quadrant_shear (hi : Integrable (Function.uncurry F)) :
    (∫ u, ∫ v, F u v) = ∫ r, ∫ u, F u (r-u) := by
  have hp := measurePreserving_prod_sub (volume : Measure ℝ) volume
  have he := hp.measurable.measurableEmbedding (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,h⟩
    exact Prod.ext rfl (by dsimp; linarith))
  have hh := hp.integral_comp he (Function.uncurry F)
  have hcomp : Integrable (fun p : ℝ × ℝ => Function.uncurry F (p.1,p.2-p.1))
      (volume.prod volume) := hp.integrable_comp_of_integrable hi
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) := hi
  rw [integral_prod_symm _ hcomp,integral_prod _ hprod] at hh
  exact hh.symm

private theorem quadrant_slice (hn : ∀ u v, u < 0 ∨ v < 0 → F u v = 0)
    {r : ℝ} (hr : 0 < r) :
    (∫ u, F u (r-u)) = r * ∫ t in Ioo (0:ℝ) 1, F (r*t) (r*(1-t)) := by
  have hs : (∫ u in Icc 0 r, F u (r-u)) = ∫ u, F u (r-u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    apply hn
    by_cases h : 0 ≤ u
    · exact Or.inr (sub_neg.mpr (lt_of_not_ge fun h' => hu ⟨h,h'⟩))
    · exact Or.inl (lt_of_not_ge h)
  have hm := intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun u => F u (r-u)) hr.ne'
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioc,hs,smul_eq_mul] at hm
  simp_rw [mul_sub,mul_one]
  rw [hm,mul_inv_cancel_left₀ hr.ne']

/-- `lem:cal`. Group an integrable density supported in the positive
quadrant by the sum and the ratio of the first coordinate to the sum. -/
theorem quadrant_integral (hi : Integrable (Function.uncurry F))
    (hn : ∀ u v, u < 0 ∨ v < 0 → F u v = 0) :
    (∫ u, ∫ v, F u v) =
      ∫ r in Ioi (0:ℝ), r * ∫ t in Ioo (0:ℝ) 1, F (r*t) (r*(1-t)) := by
  have hs : (∫ r in Ici (0:ℝ), ∫ u, F u (r-u)) = ∫ r, ∫ u, F u (r-u) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    have hr' : r < 0 := lt_of_not_ge hr
    have he (u : ℝ) : F u (r-u) = 0 := by
      by_cases hu : u < 0
      · exact hn _ _ (Or.inl hu)
      · exact hn _ _ (Or.inr (by linarith))
    simp only [he,integral_zero]
  rw [quadrant_shear hi,← hs,integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hr => quadrant_slice hn hr)

end CLRT.Laplace
