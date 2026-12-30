module

public import CLRT.InversionCoefficient
public import CLRT.Sphere

/-!
# The support supremum in the fixed-radius likelihood

A bound on all projections for finite structural coefficients extends
to a homogeneous quadratic inequality on the full right-factor plane.
-/

@[expose] public section
noncomputable section

open Set
namespace CLRT.CHJ
open Inversion

variable {k : ℕ}

private theorem dot_bound_nonneg (j : Fin k) (v : Fin k → ℝ) {r : ℝ}
    (h : ∀ u, colSq u = 1 → colDot u v ≤ r) : 0 ≤ r := by
  let e := (Pi.single j 1 : Fin k → ℝ)
  have he : colSq e = 1 := by simp [e,colSq,Pi.single_apply,ite_pow]
  have hn : colSq (-e) = 1 := by simpa [colSq] using he
  have hm : colDot (-e) v = -colDot e v := by simp [colDot,Finset.sum_neg_distrib]
  have ht := h _ hn
  rw [hm] at ht
  linarith only [ht,h _ he]

private theorem dot_bound_sq (v : Fin k → ℝ) {r : ℝ}
    (h : ∀ u, colSq u = 1 → colDot u v ≤ r) : colSq v ≤ r^2 := by
  by_cases hv : 0 < colSq v
  · have hu : colSq (direction v) = 1 := by
      rw [direction,colSq_smul,inv_pow,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']
    have he : colDot (direction v) v = Real.sqrt (colSq v) := by
      calc
        _ = (Real.sqrt (colSq v))⁻¹ * colSq v := by
          simp only [direction,colDot,colSq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
            mul_assoc,pow_two]
        _ = _ := by
          rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hv).ne',← pow_two,Real.sq_sqrt hv.le]
    have ht := h _ hu
    rw [he] at ht
    exact (Real.sq_sqrt hv.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2)
  · exact (le_of_not_gt hv).trans (sq_nonneg _)

private theorem structural_bound (C : Coordinates) (S T : Fin k → ℝ) (β w r : ℝ)
    (h : ∀ u, colSq u = 1 →
      colDot u (fitColumn S T (coefficient C β).1 (coefficient C β).2) ≤ r) :
    colSq (fitColumn S T (C.a β w) (C.b β w)) ≤ r^2*((C.a β w)^2 + (C.b β w)^2) := by
  let d := w * axisNorm C β
  have hv := (axisNorm_pos C β).ne'
  have ha : C.a β w = d*(coefficient C β).1 := by
    rw [coefficient,mul_assoc,mul_div_cancel₀ _ hv]
    simp [Coordinates.a,mul_assoc]
  have hb : C.b β w = d*(coefficient C β).2 := by
    rw [coefficient,mul_assoc,mul_div_cancel₀ _ hv]
    simp [Coordinates.b]
  have he : fitColumn S T (C.a β w) (C.b β w) =
      d • fitColumn S T (coefficient C β).1 (coefficient C β).2 := by
    funext i
    simp only [fitColumn,ha,hb,Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc]
  rw [he,colSq_smul,ha,hb,mul_pow d,mul_pow d,← mul_add,coefficient_unit,mul_one,mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_left (dot_bound_sq _ h) (sq_nonneg _)

private theorem plane_bound (C : Coordinates) (S T : Fin k → ℝ) (r : ℝ)
    (h : ∀ β, ∀ u, colSq u = 1 →
      colDot u (fitColumn S T (coefficient C β).1 (coefficient C β).2) ≤ r)
    (x y : ℝ) : colSq (fitColumn S T x y) ≤ r^2*(x^2+y^2) := by
  by_cases hx : x = 0
  · have hb := structural_bound C S T C.β₀ (y/C.r₂) r (h C.β₀)
    rwa [(C.null_means y).1,(C.null_means y).2,← hx] at hb
  · refine C.extend_to_line (fun a b => colSq (fitColumn S T a b))
      (fun a b => r^2*(a^2+b^2)) hx ?_ ?_ ?_ y
    · unfold colSq fitColumn
      fun_prop
    · fun_prop
    · intro β w _ he
      rw [← he]
      exact structural_bound C S T β w r (h β)

/-- Appendix `sec:chjproof`. Finite coefficients and unit directions
come arbitrarily close to the square root of the maximal Gram eigenvalue,
even when the maximizing right factor lies on the omitted line. -/
theorem projection_near (j : Fin k) (C : Coordinates) (S T : Fin k → ℝ)
    {r : ℝ} (hr : r < Real.sqrt (gramPlus (colSq S) (colSq T) (colDot S T))) :
    ∃ β u, colSq u = 1 ∧
      r < colDot u (fitColumn S T (coefficient C β).1 (coefficient C β).2) := by
  by_contra! h
  have hr₀ := dot_bound_nonneg j _ (h 0)
  obtain ⟨x,y,hu,hm⟩ := (fitted_sum_max S T).1
  have hb := plane_bound C S T r h x y
  rw [hm,hu,mul_one] at hb
  exact hr.not_ge ((Real.sqrt_le_iff).mpr ⟨hr₀,hb⟩)

end CLRT.CHJ
