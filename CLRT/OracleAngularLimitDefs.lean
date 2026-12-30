module

public import CLRT.OracleAngle
public import CLRT.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace CLRT.Oracle
variable {k : ℕ}

/-- Appendix `sec:dirproof`. Squared length orthogonal to a unit vector. -/
def perp (u t : Fin k → ℝ) := colSq t - (colDot u t)^2

/-- Appendix `sec:dirproof`. Cosine of the angle between unoriented lines. -/
def cosLine (u T : Fin k → ℝ) := |colDot u T| / Real.sqrt (colSq T)

/-- Appendix `sec:dirproof`. Unit vector along the observed column away from zero. -/
def lineUnit (T : Fin k → ℝ) := (Real.sqrt (colSq T))⁻¹ • T

/-- Appendix `sec:dirproof`. A projection cannot increase squared length. -/
theorem perp_mem (u t : Fin k → ℝ) (hu : colSq u = 1) :
    perp u t ∈ Icc 0 (colSq t) := by
  have h : colDot u t ^ 2 ≤ colSq u * colSq t :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u t
  rw [hu,one_mul] at h
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (sq_nonneg _)⟩

private theorem colDot_shift (u t : Fin k → ℝ) (b : ℝ) (hu : colSq u = 1) :
    colDot u (b • u + t) = b + colDot u t := by
  calc
    colDot u (b • u + t) = b * colSq u + colDot u t := by
      simp only [colDot,colSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hu,mul_one]

/-- Appendix `sec:dirproof`. A shift along u does not affect the residual. -/
theorem perp_shift (u t : Fin k → ℝ) (b : ℝ) (hu : colSq u = 1) :
    perp u (b • u + t) = perp u t := by
  have hf : b • u + t = fitColumn u t b 1 := by
    funext i
    simp [fitColumn]
  rw [perp,perp,colDot_shift u t b hu,hf,fitColumn_sq,hu]
  ring

/-- Appendix `sec:dirproof`. Length bound on the event ‖t‖ ≤ |b|/2. -/
theorem length_good (b : ℝ) (hb : b ≠ 0) (u t : Fin k → ℝ) (hu : colSq u = 1)
    (ht : colSq t ≤ b^2/4) :
    0 < b^2 ∧ b^2 ≤ 4 * colSq (b • u + t) := by
  obtain ⟨ht₁,_⟩ := perp_mem u t hu
  obtain ⟨ht₂,_⟩ := perp_mem u (b • u + t) hu
  rw [perp] at ht₁
  rw [perp,colDot_shift u t b hu] at ht₂
  exact ⟨sq_pos_of_ne_zero hb,by linarith only [ht,ht₁,ht₂,sq_nonneg (b + 2*colDot u t)]⟩

/-- Appendix `sec:dirproof`. Normalization yields a unit vector at positive length. -/
theorem lineUnit_unit (T : Fin k → ℝ) (hT : 0 < colSq T) : colSq (lineUnit T) = 1 := by
  rw [lineUnit,colSq_smul,inv_pow,Real.sq_sqrt hT.le,inv_mul_cancel₀ hT.ne']

/-- Appendix `sec:dirproof`. Squared sine times observed squared length equals
the squared noise orthogonal to the mean direction. -/
theorem cosLine_identity (u t : Fin k → ℝ) (b : ℝ) (hu : colSq u = 1)
    (hq : 0 < colSq (b • u + t)) :
    colSq (b • u + t) * (1 - cosLine u (b • u + t)^2) = perp u t := by
  rw [cosLine,div_pow,sq_abs,Real.sq_sqrt hq.le,mul_sub,mul_one,
    mul_div_cancel₀ _ hq.ne',← perp_shift u t b hu]
  rfl

end CLRT.Oracle
