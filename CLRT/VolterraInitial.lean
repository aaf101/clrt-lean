module

public import CLRT.VolterraEntry
public import CLRT.VolterraDiagonalDefs
public import CLRT.VolterraReal
import CLRT.SingularityPositiveDef
import Mathlib.Tactic.Ring

/-! The initial row of the Volterra equation in `lem:flat`. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped ComplexConjugate
namespace CLRT.Volterra
open Kummer

/-- `eq:volterra`. Dividing the zeroth row by the continued diagonal gives
the multiplier for the nonsingular fixed point equation. -/
def initial (F : ℂ → ℂ) (s L c y : ℂ) (t : ℝ) :=
  rawEntry F s L c 0 0 y t / D s L c y

variable {F : ℂ → ℂ} {s L c ω ν : ℂ} {d x C δ a H : ℝ} {g : ℝ → ℂ}

/-- `lem:flat`. At the origin the initial multiplier is the exponent ω. -/
theorem initial_zero (hF : F 0 = ν*c/2) (hD : D s L c 0 ≠ 0)
    (hL : L ≠ 0) (t : ℝ) : initial F s L c 0 t = L*ν/2 := by
  rw [initial,rawEntry,mul_zero,mul_zero,sub_zero,Nat.sub_zero,
    kernel_M_normalization _ _ _ _ hF,← D_zero]
  have ht : transport s L 0 0 0 = 1 := by simp [transport,binom,div_self hL]
  rw [ht,one_mul,mul_div_cancel_right₀ _ hD]

theorem real_D (s L c y : ℝ) : conj (D s L c y) = D s L c y := by
  by_cases hy : y = 0
  · have hr : (deriv (M s) ↑(L*c/2)).im = 0 := by
      have h := Singularity.coeff_real (F := M s) (x := L*c/2)
        ((entire_x s).analyticAt _) (Eventually.of_forall (real_M s)) 1
      simpa [Singularity.coeff,iteratedDeriv_one] using h
    push_cast at hr
    rw [hy,Complex.ofReal_zero,D_zero,map_mul,map_div₀,Complex.conj_ofReal,
      map_ofNat,Complex.conj_eq_iff_im.mpr hr]
  · have h₁ := Complex.conj_eq_iff_im.mpr (real_M s (L*c/2))
    have h₂ := Complex.conj_eq_iff_im.mpr (real_M s ((L-y)*c/2))
    push_cast at h₁ h₂
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hy)
    rw [← Complex.conj_ofReal y,← map_mul,Complex.conj_ofReal,D_mul,map_sub,h₁,h₂]

/-- `lem:flat`. The initial row is real on the real rectangle whenever
the original calibration density is real there. -/
theorem initial_real (hF : ∀ y ∈ Icc (0:ℝ) d, (F y).im = 0)
    (s L c : ℝ) (hL : d < L) {y t : ℝ}
    (hy : y ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) :
    (initial F s L c y t).im = 0 := by
  have hr : (1-t)*y ∈ Icc 0 d :=
    scaled_mem hy ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  apply Complex.conj_eq_iff_im.mp
  rw [initial,map_div₀,real_D,rawEntry,map_mul,← Complex.ofReal_sub,
    show (1-(t:ℂ))*(y:ℂ) = ↑((1-t)*y) by push_cast; rfl,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,
    real_transport s (sub_pos.mpr (hy.2.trans_lt hL)) hr.1,real_kernel hF s _ c _ hr]

/-- `eq:volterra`. The fixed point of the divided initial row solves
the original zeroth equation, including at x = 0. -/
theorem equation_initial (hm : M s (L*c/2) = 0)
    (hD : ∀ y ∈ Icc (0:ℝ) d, D s L c y ≠ 0)
    (h : Controlled (movingRows F s L c) ω g d C δ a H) (hx : x ∈ Icc 0 d)
    (hg : g x = ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * initial F s L c x t * g (t*x)) :
    Equation F s L c ω (weights F s L c ω g) 0 x := by
  rw [zeroth_equation_iff h hx,D_factor hm,mul_assoc,hg,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [initial,rawEntry,Nat.sub_zero,
    show (1-(t:ℂ))*(x:ℂ) = ↑((1-t)*x) by push_cast; rfl,
    ← Complex.ofReal_mul,← mul_assoc (D s L c x),mul_left_comm (D s L c x),
    mul_div_cancel₀ _ (hD x hx),mul_assoc]

end CLRT.Volterra
