module

public import CLRT.MovingReserveIntegral
public import CLRT.MovingReserveSegment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional bounds and validity for the matched strips for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Conditional

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

private theorem span_sq (hC : 0 < C) (ht : 1 ≤ t) (hR : 1 ≤ D*t) :
    spanBound C D t ^ 2 ≤ (4*C+2*D+2)*t := by
  unfold spanBound
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2*C by positivity),
    Real.sq_sqrt (show 0 ≤ D*t+1 by linarith),
    sq_nonneg (Real.sqrt (2*C)-Real.sqrt (D*t+1)),ht,
    mul_le_mul_of_nonneg_left ht hC.le]

private theorem square_envelope (hη : 0 < η) (a x : ℝ) :
    2*x*a ≤ η^2/64*a^2 + 64/η^2 * x^2 := by
  field_simp
  nlinarith only [sq_nonneg (η^2*a-64*x)]

theorem loss_envelope (hC : 0 < C) (hD : 0 < D) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → 1 ≤ D*t → ∀ a : ℝ,
      spanBound C D t^2*a^2*Real.exp (2*spanBound C D t*a) ≤
        M*a^2*Real.exp (η^2/64*a^2+M*t) := by
  let R := 4*C+2*D+2
  have hR : 0 < R := by unfold R; positivity
  let M := max R (1+64/η^2*R)
  have hM : 0 < M := hR.trans_le (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro t ht hd a
  let x := spanBound C D t
  have hx : x^2 ≤ R*t := span_sq hC ht hd
  have hp : 0 ≤ t := zero_le_one.trans ht
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hx' : x^2 ≤ M*Real.exp t := hx.trans (mul_le_mul (le_max_left _ _) he hp hM.le)
  have he' : t + 2*x*a ≤ η^2/64*a^2+M*t := by
    linarith only [square_envelope hη a x,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ 64/η^2 by positivity),
      mul_le_mul_of_nonneg_right (show 1+64/η^2*R ≤ M from le_max_right _ _) hp]
  calc
    _ ≤ M*Real.exp t*a^2*Real.exp (2*x*a) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' (sq_nonneg _))
        (Real.exp_pos _).le
    _ = M*a^2*Real.exp (t + 2*x*a) := by rw [Real.exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (by positivity)

private theorem denominator (ht : 0 ≤ t) (hb : 0 ≤ b) (hbt : b ≤ t) :
    t^2*(1+b*t) ≤ Real.exp (4*t) := by
  have he : t+1 ≤ Real.exp t := Real.add_one_le_exp _
  have h₁ : t^2 ≤ (Real.exp t)^2 := by gcongr;linarith
  have h₂ : 1+b*t ≤ (Real.exp t)^2 := by
    refine le_trans (b:=(t+1)^2) ?_ (pow_le_pow_left₀ (by positivity) he _)
    nlinarith
  rw [show 4*t=t+t+(t+t) by ring, Real.exp_add,Real.exp_add,← sq (Real.exp t)]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)


theorem lower_envelope (hε : 0 < ε) {k : ℝ} (hk : 0 < k) (n : ℕ) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t a b : ℝ, 0 < t → 1 ≤ D*t → 0 ≤ b → b ≤ t →
      c*a^2*Real.exp (9/10*D*a-(2*D+4)*t) ≤
        mass n ε (D*t)*k*a^2*Real.exp (9/10*D*a)/(t^2*(1+b*t)) := by
  obtain ⟨k',hk',hm⟩ := mass_bound n hε
  refine ⟨k'*k,by positivity,?_⟩
  intro t a b ht hd hb hbt
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ k'*k*a^2*Real.exp (9/10*D*a-(2*D+4)*t)*Real.exp (4*t) :=
      mul_le_mul_of_nonneg_left (denominator ht.le hb hbt) (by positivity)
    _ = k'*Real.exp (-2*(D*t))*k*a^2*Real.exp (9/10*D*a) := by
      rw [mul_assoc,← Real.exp_add,show 9/10*D*a-(2*D+4)*t+4*t=-2*(D*t)+9/10*D*a by ring,
        Real.exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hm _ hd) hk.le) (sq_nonneg _)) (Real.exp_pos _).le

end CLRT.MovingReserve
