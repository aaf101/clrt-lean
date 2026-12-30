module

public import CLRT.FisherScalar
public import CLRT.ABCData
public import CLRT.SwapResidual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}

open WithLp
open scoped RealInnerProductSpace

/-- Residual contribution to the projection in `sec:fisher`. -/
def cross (v u S : Fin k → ℝ) := colDot u S - colDot v u * colDot v S

private theorem dot_residual (v u S : Fin k → ℝ) :
    colDot u (Swap.residual v S) = colDot u S - colDot v S * colDot u v := by
  simp only [Swap.residual,colDot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  apply congrArg (_ - ·)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cross_sq (v u S : Fin k → ℝ) (hv : colSq v = 1) :
    cross v u S ^ 2 ≤ perp v u * perp v S := by
  have he : colDot (Swap.residual v u) v = 0 := by
    rw [show colDot (Swap.residual v u) v = colDot v (Swap.residual v u) by
      simp [colDot,mul_comm],dot_residual]
    rw [show colDot v v = 1 by simpa [colDot,colSq,pow_two] using hv,mul_one,sub_self]
  have h : (colDot (Swap.residual v u) (Swap.residual v S))^2 ≤
      colSq (Swap.residual v u) * colSq (Swap.residual v S) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Swap.residual v u) (Swap.residual v S)
  rw [dot_residual,he,mul_zero,sub_zero,Swap.residual_sq v u hv,Swap.residual_sq v S hv,
    show colDot (Swap.residual v u) S = colDot S (Swap.residual v u) by simp [colDot,mul_comm],
    dot_residual, show colDot S u = colDot u S by simp [colDot,mul_comm],
    show colDot S v = colDot v S by simp [colDot,mul_comm]] at h
  exact h

theorem reflected (T : Fin k → ℝ) (hT : 0 < colSq T) :
    ∃ H : Vec k ≃ₗᵢ[ℝ] Vec k, rotate H T = T ∧ ∀ u S,
      colDot u (rotate H S) =
        colDot (lineUnit T) u * colDot (lineUnit T) S - cross (lineUnit T) u S := by
  let v := lineUnit T
  have hv := lineUnit_unit T hT
  let H := (ℝ ∙ (toLp 2 v : Vec k)).reflection
  have hv' : rotate H v = v :=
    congrArg ofLp (Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_span_singleton_self (R := ℝ) (toLp 2 v : Vec k)))
  refine ⟨H,?_,?_⟩
  · have he : T = √(colSq T) • v := by
      unfold v lineUnit
      rw [smul_inv_smul₀ (sqrt_pos.mpr hT).ne']
    conv_lhs => arg 2; rw [he]
    rw [rotate,toLp_smul,map_smul,ofLp_smul,← rotate,hv',← he]
  · intro u S
    have he : rotate H S = (2 * colDot v S) • v - S := by
      have h : inner ℝ (toLp 2 v : Vec k) (toLp 2 S) = colDot v S := by
        simp [PiLp.inner_apply,colDot,mul_comm]
      unfold rotate H
      rw [Submodule.reflection_singleton_apply,h,ofLp_sub,ofLp_smul,ofLp_smul]
      simp [norm_sq_col,hv,v,two_smul,two_mul,add_smul]
    rw [he,cross]
    change _ = colDot v u * colDot v S - (colDot u S - colDot v u * colDot v S)
    rw [show colDot v u = colDot u v by simp [colDot,mul_comm]]
    simp only [colDot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib]
    simp_rw [show ∀ j, u j*(2*(∑ i, v i*S i)*v j) = 2*(∑ i, v i*S i)*(u j*v j) by
      intro j; ring,← Finset.mul_sum]
    ring

theorem line_dot (T u : Fin k → ℝ) :
    |colDot (lineUnit T) u| = cosLine u T := by
  have he : colDot (lineUnit T) u = (√(colSq T))⁻¹ * colDot T u := by
    simp only [colDot,lineUnit,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [he,abs_mul,abs_inv,abs_of_nonneg (sqrt_nonneg _),cosLine,div_eq_inv_mul]
  simp [colDot,mul_comm]

theorem good_angle (b : ℝ) (hb : b ≠ 0) (u t : Fin k → ℝ) (hu : colSq u = 1)
    (ht : colSq t ≤ b^2/1024) :
    let T := b • u + t
    let v := lineUnit T
    b^2/4 ≤ colSq T ∧ 1/2 ≤ |colDot v u| ∧ |colDot v u| ≤ 1 ∧
      b^2 * perp v u ≤ 8*colSq t ∧ perp v u ≤ 1/128 := by
  intro T v
  have hp := sq_pos_of_ne_zero hb
  obtain ⟨hq,h₁,h₂,h₃⟩ := angle_control b hb u t hu (by linarith)
  have hρ : |colDot v u| = |colDot u T| / √(colSq T) := line_dot T u
  change 1/2 ≤ |colDot u T| / √(colSq T) at h₁
  change |colDot u T| / √(colSq T) ≤ 1 at h₂
  change b^2*(1-|colDot u T| / √(colSq T)) ≤ 4*colSq t at h₃
  rw [← hρ] at h₁ h₂ h₃
  have h₄ : b^2 * perp v u ≤ 8*colSq t := by
    rw [perp,hu]
    have h := mul_nonneg hp.le (sq_nonneg (1-|colDot v u|))
    rw [sub_sq,sq_abs] at h
    linarith only [h,h₃]
  exact ⟨hq,h₁,h₂,h₄,le_of_mul_le_mul_left (by linarith only [h₄,ht]) hp⟩

theorem projected_stats (T S : Fin k → ℝ) :
    ABC.yStat (S,T) = colDot (lineUnit T) S ^ 2 ∧
      ABC.dStat (S,T) = perp (lineUnit T) S := by
  have hd := perp_lineUnit T S
  rw [perp,show colDot T S = colDot S T by simp [colDot,mul_comm]] at hd
  exact ⟨(sub_right_inj.mp hd).symm,hd.symm⟩

end CLRT.Fisher

