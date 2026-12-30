module

public import CLRT.AngularOuter
public import CLRT.AngularLagDomain
public import CLRT.LaplaceWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining the two uniform remainders in `lem:flat`. -/

@[expose] public section
noncomputable section
open Set Filter Topology CLRT.Kummer
namespace CLRT.Volterra

/-- The left hand side of `lem:flat` before the absolute value. -/
def boundaryWeight (s L c ω : ℂ) (w : ℕ → ℝ → ℂ) (v d q U : ℝ) :=
  outer ω q d (fun ξ => angularIntegral s (L-ξ) c (fun m => w m ξ) v U)

theorem boundaryWeight_real (s L ω : ℂ) (w : ℕ → ℝ → ℂ)
    {v c U : ℝ} (hc : 0 ≤ c) (hU : 0 ≤ U) (hv : v ∈ Icc (0:ℝ) 1) (d q : ℝ) :
    boundaryWeight s L c ω w v d q U =
      ∫ ξ in (0:ℝ)..d, (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) *
        finitePart s v (fun x => amplitude s (fun m => w m ξ) x *
          AngularMixture.KC (L-ξ) x c U) := by
  simp only [boundaryWeight,outer,angularIntegral_real _ _ _ hc hU hv]

private theorem polynomial_factor {q : ℝ} (hq : 0 ≤ q) :
    1 + q ≤ Real.exp (2*Real.sqrt q) := by
  have h := Real.add_one_le_exp (Real.sqrt q)
  rw [two_mul,Real.exp_add]
  nlinarith only [Real.sq_sqrt hq,Real.sqrt_nonneg q,sq_le_sq'
    (by linarith [Real.sqrt_nonneg q,Real.exp_pos (Real.sqrt q)] :
      -Real.exp (Real.sqrt q) ≤ Real.sqrt q + 1) h]


/-- `lem:flat`. Absorb the polynomial factor and sum the two
errors without changing the leading exponential rate. -/
theorem flat_error {C K a : ℝ} (hC : 0 < C) (hK : 0 < K) (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ {q : ℝ}, 0 ≤ q → ∀ {r : ℝ} {x y : ℂ},
      ‖x-y‖ ≤ K*Real.exp (-r/2+K*Real.sqrt q)/a →
      ‖y‖ ≤ C*(1+q)*Real.exp (-r/2) →
      ‖x‖ ≤ M*Real.exp (-r/2+M*Real.sqrt q) := by
  let M := K/a+C+(K+2)
  have hm : 0 < K/a+C := by positivity
  have hM : 0 < M := by unfold M; positivity
  have h₁ : K ≤ M := by unfold M; linarith
  have h₂ : 2 ≤ M := by unfold M; linarith
  have h₃ : K/a + C ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M,hM,?_⟩
  intro q hq r x y hx hy
  have hb : ‖x-y‖ ≤ K/a * Real.exp (-r/2+M*Real.sqrt q) := by
    rw [div_mul_eq_mul_div]
    exact hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)))) hK.le) ha.le)
  have hc : ‖y‖ ≤ C * Real.exp (-r/2+M*Real.sqrt q) := by
    rw [Real.exp_add,← mul_assoc,mul_right_comm]
    exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((polynomial_factor hq).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)))) hC.le) (Real.exp_pos _).le)
  have he := add_le_add hb hc
  rw [← add_mul] at he
  exact (norm_le_norm_sub_add x y).trans
    (he.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le))

end CLRT.Volterra
