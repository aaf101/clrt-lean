module

public import CLRT.PlugPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {N : ℕ} {s : ℝ}

def shiftDiff (P : Pair N) (d : ℝ) (F : Mat → ℝ) :=
  (∫ s, ((∫ E, F (P.plus (hPlus P.r s)+E) ∂noise d) +
          (∫ E, F (P.plus (hMinus P.r s)+E) ∂noise d))/2 ∂refLaw N) -
    ((∫ E, F (P.minus true + E) ∂noise d) +
      (∫ E, F (P.minus false + E) ∂noise d))/2

theorem Pair.h_mem (P : Pair N) (hs : s ∈ Icc (0:ℝ) 1) :
    hPlus P.r s ∈ Icc (0:ℝ) 1 ∧ hMinus P.r s ∈ Icc (0:ℝ) 1 := by
  have h₁ := P.r_pos.le
  have h₂ := sub_nonneg.mpr P.r_lt.le
  have h₃ := sub_nonneg.mpr hs.2
  have h : hPlus P.r s + (√P.r * √(1-s) - √(1-P.r) * √s)^2 = 1 := by
    rw [hPlus,sqrt_mul h₁,sqrt_mul h₂]
    calc
      _ = ((√P.r)^2+(√(1-P.r))^2)*((√s)^2+(√(1-s))^2) := by ring
      _ = 1 := by rw [sq_sqrt h₁,sq_sqrt h₂,sq_sqrt hs.1,sq_sqrt h₃]; ring
  have hp : hPlus P.r s ≤ 1 := by linarith only [h,sq_nonneg (√P.r * √(1-s) - √(1-P.r) * √s)]
  have hm : hMinus P.r s ≤ hPlus P.r s := by
    unfold hMinus hPlus
    linarith only [mul_nonneg (sqrt_nonneg (P.r*s)) (sqrt_nonneg ((1-P.r)*(1-s)))]
  exact ⟨⟨sq_nonneg _,hp⟩,sq_nonneg _,hm.trans hp⟩

end CLRT.Plug
