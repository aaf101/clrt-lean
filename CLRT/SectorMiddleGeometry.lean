module

public import CLRT.SectorBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry of the middle part of the contour in `eq:continuation-sectors`
-/

@[expose] public section
noncomputable section
open Set
open scoped ComplexConjugate
namespace CLRT.Sector
open Complex (I)

def middleEdge (d a b : ℂ) :=
  (a = d ∧ b = d - I) ∨ (a = d - I ∧ b = 1 + d - I) ∨
    (a = 1 + d - I ∧ b = 1 + d)

variable {d a b : ℂ} {t : ℝ}

/-- Parametrize the three sides used in the proof of `eq:continuation-sectors`. -/
theorem middle_coordinates (hab : middleEdge d a b) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖b - a‖ = 1 ∧ ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1,
      (x = 0 ∨ y = 1 ∨ x = 1) ∧ a + t * (b-a) = d + x - y * I := by
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨by simp,0,by simp,t,ht,Or.inl rfl,?_⟩
    push_cast
    ring
  · refine ⟨?_,t,ht,1,by simp,Or.inr (Or.inl rfl),?_⟩
    · rw [show 1 + d - I - (d - I) = 1 by ring, norm_one]
    push_cast
    ring
  · refine ⟨by simp,1,by simp,1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      Or.inr (Or.inr rfl),?_⟩
    push_cast
    ring


private theorem downward (hd : ‖d‖ = 1/4) (hi : d.im ≤ 0) {y : ℝ} (hy : 0 ≤ y) :
    1/4 ≤ ‖d - y*I‖ := by
  have h : ‖d‖^2 ≤ ‖d - y*I‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [hd] at h
  nlinarith [norm_nonneg (d - y*I)]

/-- Uniform bounds on both squared coordinates in `eq:continuation-sectors`. -/
theorem middle_bounds (hd : ‖d‖ = 1/4) (hi : d.im ≤ 0) (hab : middleEdge d a b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let T := a + t*(b-a)
    T.im ≤ 0 ∧ 1/4 ≤ ‖T‖ ∧ 1/4 ≤ ‖1-T‖ ∧ ‖1-T‖ ≤ 4 := by
  obtain ⟨_,x,hx,y,hy,H,he⟩ := middle_coordinates hab ht
  dsimp only
  rw [he]
  let T := d + x - y*I
  have him : T.im = d.im-y := by simp [T]
  have hre : T.re = d.re+x := by simp [T]
  have hi' : (1-T).im = -T.im := by simp
  have hr' : (1-T).re = 1-T.re := by simp
  change T.im ≤ 0 ∧ 1/4 ≤ ‖T‖ ∧ 1/4 ≤ ‖1-T‖ ∧ ‖1-T‖ ≤ 4
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm d).trans hd.le)
  refine ⟨by linarith [hy.1],?_,?_,?_⟩
  · rcases H with rfl|rfl|rfl
    · simpa [T] using downward hd hi hy.1
    · linarith [(abs_le.mp (Complex.abs_im_le_norm T)).1]
    · linarith [Complex.re_le_norm T]
  · rcases H with rfl|rfl|rfl
    · linarith [Complex.re_le_norm (1-T)]
    · linarith [(abs_le.mp (Complex.abs_im_le_norm (1-T))).2]
    · rw [show 1-T = -(d-y*I) by unfold T; push_cast; ring, norm_neg]
      exact downward hd hi hy.1
  · refine (norm_sub_le _ _).trans ?_
    unfold T
    have hl := norm_sub_le (d + x) (y*I)
    rw [norm_mul, Complex.norm_I, mul_one,Complex.norm_real, Real.norm_of_nonneg hy.1] at hl
    have hu := norm_add_le d (x:ℂ)
    rw [hd,Complex.norm_real, Real.norm_of_nonneg hx.1] at hu
    rw [norm_one]
    linarith [hx.2,hy.2]


/-- The three segments in `eq:continuation-sectors` avoid both branch points. -/
theorem middle_geometry (hd : ‖d‖ = 1/4) (hi : d.im ≤ 0) (hab : middleEdge d a b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let T := a + t*(b-a)
    T.im ≤ 0 ∧ T ≠ 0 ∧ T ≠ 1 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := middle_bounds hd hi hab ht
  refine ⟨h₁,norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h₂),?_⟩
  intro he
  change a + t*(b-a) = 1 at he
  rw [he,sub_self,norm_zero] at h₃
  norm_num at h₃

end CLRT.Sector

