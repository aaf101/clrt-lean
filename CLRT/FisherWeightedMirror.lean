module

public import CLRT.FisherWeightedStrip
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
variable {X r e W Y h : ℝ}

open Conditional (gaussian)

/-- The second member of a pair of directions at fixed T in `eq:fisher`. -/
def mirror (T u : Fin k → ℝ) :=
  (2*colDot (lineUnit T) u) • lineUnit T - u

theorem mirror_meas : Measurable (Function.uncurry (mirror (k := k))) := by
  unfold Function.uncurry mirror lineUnit colSq colDot
  fun_prop

theorem mirror_dot (T u S : Fin k → ℝ) :
    colDot (mirror T u) S = colDot (lineUnit T) u * colDot (lineUnit T) S -
      cross (lineUnit T) u S := by
  let v := lineUnit T
  unfold mirror cross
  change colDot ((2 * colDot v u) • v - u) S =
    colDot v u * colDot v S - (colDot u S - colDot v u * colDot v S)
  simp only [colDot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib]
  simp_rw [show ∀ j, 2*(∑ i, v i*u i)*v j*S j = 2*(∑ i, v i*u i)*(v j*S j) by
    intro j;ring,← Finset.mul_sum]
  ring

private theorem mirror_eq (T : Fin k → ℝ) :
    ∃ H : Vec k ≃ₗᵢ[ℝ] Vec k, rotate H T = T ∧ mirror T = rotate H := by
  rcases (show 0 ≤ colSq T by unfold colSq; positivity).eq_or_lt with h|h
  · have h' := (colSq_eq_zero T).mp h.symm
    subst T
    refine ⟨LinearIsometryEquiv.neg ℝ,?_,?_⟩
    · simp [rotate]
    · funext u
      simp [mirror,lineUnit,rotate]
  obtain ⟨H,hH,hr⟩ := reflected T h
  refine ⟨H,hH,?_⟩
  funext u i
  have he := mirror_dot T u (Pi.single i 1)
  rw [mul_comm (colDot (lineUnit T) u),
    show cross (lineUnit T) u (Pi.single i 1) = cross (lineUnit T) (Pi.single i 1) u by
      simp [cross,colDot,mul_comm],← hr] at he
  simpa [colDot,Pi.single_apply] using he

theorem mirror_preserves (T : Fin k → ℝ) :
    (directions k).map (mirror T) = directions k ∧
      ∀ u, colSq (mirror T u) = colSq u ∧ colDot (mirror T u) T = colDot u T := by
  obtain ⟨H,hH,he⟩ := mirror_eq T
  rw [he]
  refine ⟨directions_rotate H, fun u => ⟨?_,?_⟩⟩
  · simpa [colSq,colDot,sq] using rotate_dot H u u
  · simpa only [hH] using rotate_dot H u T

theorem mirror_distance (T u : Fin k → ℝ) (hT : 0 < colSq T) :
    colSq (u - mirror T u) = 4*perp (lineUnit T) u := by
  have he : u - mirror T u = (2:ℝ) • Swap.residual (lineUnit T) u := by
    rw [mirror,Swap.residual,mul_smul,smul_sub,two_smul ℝ,two_smul ℝ]
    abel
  rw [he,colSq_smul,Swap.residual_sq _ _ (lineUnit_unit T hT)]
  norm_num

theorem mirror_noise (b : ℝ) (T u : Fin k → ℝ) :
    colSq (T - b • mirror T u) = colSq (T - b • u) := by
  obtain ⟨H,hH,he⟩ := mirror_eq T
  have hm : T - b • mirror T u = rotate H (T - b • u) := by
    rw [he]
    conv_lhs => lhs; rw [← hH]
    simp only [rotate,WithLp.toLp_sub,WithLp.toLp_smul,map_sub,map_smul,
      WithLp.ofLp_sub,WithLp.ofLp_smul]
  rw [hm]
  simpa [colSq,colDot,sq] using rotate_dot H (T-b • u) (T-b • u)

end CLRT.Fisher

