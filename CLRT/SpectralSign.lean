module

public import CLRT.SpectralSignZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace CLRT.Scale

private def W (g : ℝ → ℝ) (x : ℝ) :=
  (1-x^2)*(Real.exp (-(x^2)/2)*deriv g x) + 2*x*Real.exp (-(x^2)/2)*g x

private theorem wronskian {C lam : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) C) :
    HasDerivAt (W g) ((1-lam)*(2*Real.exp (-(x^2)/2)*(1-x^2)*g x)) x := by
  have h := (hasDerivAt_id' x).fun_pow 2
  have h₁ := (h.const_sub 1).fun_mul (spectral_flux hg he x hx)
  have h₂ := (((hasDerivAt_id' x).const_mul 2).fun_mul
    (h.fun_neg.div_const 2).exp).fun_mul (hg.differentiable (by norm_num) x).hasDerivAt
  convert h₁.add h₂ using 1
  · rfl
  norm_num
  ring

private theorem eigenvalue_lt {C lam : ℝ} (hC : 1 < C) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hlf : deriv g 0 = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    (hp : ∀ x ∈ Ioo (0:ℝ) C, 0 < g x) : lam < 1 := by
  have hd := hg.continuous_deriv (by norm_num)
  have hc := hg.continuous
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (W g)
    (fun x => (1-lam)*(2*Real.exp (-(x^2)/2)*(1-x^2)*g x)) zero_lt_one
    (by unfold W; fun_prop)
    (fun y hy => wronskian hg he ⟨hy.1.le,(hy.2.trans hC).le⟩)
  have h₁ : 0 < W g 1 := by
    simp only [W,one_pow,sub_self,zero_mul,zero_add]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (hp 1 ⟨zero_lt_one,hC⟩)
  have h₀ : W g 0 = 0 := by simp [W,hlf]
  rw [h₀,sub_zero,sub_zero,div_one] at hx'
  have hxg := hp x ⟨hx.1,hx.2.trans hC⟩
  have hs : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  exact sub_pos.mp (pos_of_mul_pos_left (h₁.trans_eq hx'.symm) (by positivity))


/-- For the scalar equation in `eq:profile`, a mode below the gap is
strictly positive in the interior and has eigenvalue strictly between
zero and one. The upper bound uses the Wronskian with 1−x² on [0,1]. -/
theorem spectral_sign {C d M lam : ℝ} (hC : 1 < C) (hd : d ∈ Ioo (0:ℝ) 1)
    (hl : 1+2*lam < M) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (h0 : g 0 = 1)
    (hlf : deriv g 0 = 0) (hr : g C = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    (ha : ∀ z ∈ Icc (0:ℝ) d, g z = 0 → gapInequality M g 0 z)
    (hb : ∀ z ∈ Icc d C, g z = 0 → g C = 0 → gapInequality M g z C) :
    0 < lam ∧ lam < 1 ∧ ∀ x ∈ Ioo (0:ℝ) C, 0 < g x := by
  have hp := Sign.eigenvalue_pos (zero_lt_one.trans hC) hg h0 hlf hr he
  have hi := Sign.interior_pos hd hl hg h0 hlf hr he ha hb hp
  exact ⟨hp,eigenvalue_lt hC hg hlf he hi,hi⟩

end CLRT.Scale

