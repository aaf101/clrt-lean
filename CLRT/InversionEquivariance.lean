module

public import CLRT.InversionDefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace CLRT.Inversion

variable {k : ℕ}

/-- Orthogonality of a two-by-two matrix in the standardized column
coordinates. The columns form an orthonormal basis. -/
structure OrthogonalPair (a b c d : ℝ) : Prop where
  first : a^2+c^2=1
  second : b^2+d^2=1
  cross : a*b+c*d=0

/-- The simultaneous action D ↦ H D G' on the observed matrix. -/
def transformColumns (H : Vec k ≃ₗᵢ[ℝ] Vec k) (a b c d : ℝ) (D : Columns k) : Columns k :=
  (rotate H (fitColumn D.1 D.2 a b), rotate H (fitColumn D.1 D.2 c d))

/-- The action w ↦ G w on unit representatives. -/
def transformDirection (a b c d : ℝ) (w : ℝ × ℝ) :=
  (a*w.1+b*w.2,c*w.1+d*w.2)

/-- Either representative of a projective direction gives the same
decision in `cor:inversion`. -/
theorem neg_mem_lines (φ : Test Data) (D : Columns k) (w : ℝ × ℝ) :
    -w ∈ lines φ D ↔ w ∈ lines φ D := by
  have h₁ : oriented (-w) D = (-(oriented w D).1,-(oriented w D).2) := by
    ext i <;> simp [oriented,mixColumns,fitColumn] <;> ring
  simp only [lines,mem_ofPred_eq,h₁,Prod.fst_neg,Prod.snd_neg,neg_sq,
    (separate_signs φ _ _).1,(separate_signs φ _ _).2]

variable {a b c d : ℝ}

theorem OrthogonalPair.det (h : OrthogonalPair a b c d) :
    a*d-b*c = 1 ∨ a*d-b*c = -1 := by
  have he : (a*d-b*c)^2 = (a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2 := by ring
  rw [h.first,h.second,h.cross] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using he : (a*d-b*c)^2 = 1^2)

theorem OrthogonalPair.length (h : OrthogonalPair a b c d) (w : ℝ × ℝ) :
    (transformDirection a b c d w).1^2+(transformDirection a b c d w).2^2 = w.1^2+w.2^2 := by
  simp only [transformDirection]
  linear_combination w.1^2*h.first + w.2^2*h.second + 2*w.1*w.2*h.cross


private theorem rotate_fit (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S T : Fin k → ℝ) (x y : ℝ) :
    fitColumn (rotate H S) (rotate H T) x y = rotate H (fitColumn S T x y) := by
  change x • rotate H S + y • rotate H T = rotate H (x • S + y • T)
  rw [rotate_add,rotate_smul,rotate_smul]

private theorem oriented_transform (h : OrthogonalPair a b c d)
    (H : Vec k ≃ₗᵢ[ℝ] Vec k) (w : ℝ × ℝ) (D : Columns k) :
    oriented (transformDirection a b c d w) (transformColumns H a b c d D) =
      (rotate H ((a*d-b*c) • (oriented w D).1), rotate H (oriented w D).2) := by
  simp only [oriented,transformDirection,transformColumns,mixColumns,rotate_fit]
  refine Prod.ext (congrArg (rotate H) ?_) (congrArg (rotate H) ?_)
  · funext i
    simp only [fitColumn,Pi.smul_apply,smul_eq_mul]
    ring
  · funext i
    simp only [fitColumn]
    linear_combination w.1*D.1 i*h.first + w.2*D.2 i*h.second +
      (w.1*D.2 i + w.2*D.1 i)*h.cross

/-- Full orthogonal equivariance of the acceptance relation in
`cor:inversion`. For a reflection, the perpendicular column changes
sign. The reduced test is invariant to that sign. -/
theorem lines_equivariant (φ : Test Data) (H : Vec k ≃ₗᵢ[ℝ] Vec k)
    (h : OrthogonalPair a b c d) (D : Columns k) (w : ℝ × ℝ) :
    w ∈ lines φ D ↔
      transformDirection a b c d w ∈ lines φ (transformColumns H a b c d D) := by
  simp only [lines,mem_ofPred_eq,h.length,oriented_transform h,
    simultaneous_rotation φ _ _ _ (rotate_dot H)]
  rcases h.det with hd|hd <;> simp [hd,(separate_signs φ _ _).1]

end CLRT.Inversion

