module

public import CLRT.CriticalBoundaryAmplitude
public import CLRT.ABCAnalytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first angular Taylor coefficient of the boundary kernel in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

private def coshRoot (x : ℂ) := ∑' j : ℕ, x^j / ((2*j).factorial:ℂ)

private theorem coshRoot_bound {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (j : ℕ) :
    ‖x^j / ((2*j).factorial:ℂ)‖ ≤ r^j / (j.factorial:ℝ) := by
  have hr := (norm_nonneg _).trans hx
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (by positivity) (by exact_mod_cast Nat.factorial_le (show j ≤ 2*j by omega))

private theorem coshRoot_deriv : HasDerivAt coshRoot (1/2) 0 := by
  let f := fun (j : ℕ) (x : ℂ) => x^j / ((2*j).factorial:ℂ)
  have hm (j : ℕ) (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : ‖f j x‖ ≤ (1:ℝ)^j / j.factorial :=
    coshRoot_bound (by simpa using (mem_ball.mp hx).le) _
  have hf (j : ℕ) : DifferentiableOn ℂ (f j) (ball 0 1) := by unfold f; fun_prop
  have hg := Real.summable_pow_div_factorial 1
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg hf isOpen_ball hm
  have he := Complex.hasSum_deriv_of_summable_norm hg hf isOpen_ball hm
    (mem_ball_self zero_lt_one)
  have hr := hd.differentiableAt (ball_mem_nhds (0:ℂ) zero_lt_one) |>.hasDerivAt
  rw [← he.tsum_eq,tsum_eq_single 1] at hr
  · have h₁ : deriv (f 1) 0 = 1/2 := by simp [f,Nat.factorial]
    rw [h₁] at hr
    exact hr
  · intro j hj
    unfold f
    rw [deriv_div_const, (hasDerivAt_pow j (0:ℂ)).deriv]
    rcases j with _|j
    · simp
    · simp [show j ≠ 0 by omega]

private theorem angular_formula (l : ℂ) {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (d : ℝ) (z : ℂ) :
    angularJ l q y d z = Complex.exp (l*(q+z*((y:ℂ)+d-q))/2) *
      coshRoot (l^2 * ((q:ℂ)*y*z*(1-z))) := by
  rw [angularJ,Kummer.kernel,max_eq_left (mul_nonneg hq hy),← mul_assoc,← Complex.exp_add,
    ← (Complex.hasSum_cosh _).tsum_eq]
  congr 1
  · push_cast
    ring_nf
  · unfold coshRoot
    apply tsum_congr
    intro j
    rw [pow_mul,mul_pow l,Sector.sqrt_sq]
    push_cast
    ring_nf

theorem angularJ_zero_deriv (l : ℂ) {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (d : ℝ) :
    HasDerivAt (angularJ l q y d) (Complex.exp (l*q/2) * (l/2) *
      ((y:ℂ)+d-q+l*q*y)) 0 := by
  have ht := hasDerivAt_id' (0:ℂ)
  have h₁ := (((ht.mul_const ((y:ℂ)+d-q)).const_add (q:ℂ)).const_mul l).div_const 2
  have h₂ := (((ht.const_mul ((q:ℂ)*y)).mul (ht.const_sub 1)).const_mul (l^2))
  have h₃ : HasDerivAt coshRoot (1/2) (l^2 * ((q:ℂ)*y*0*(1-0))) := by
    simpa only [mul_zero,zero_mul] using coshRoot_deriv
  have h₀ : coshRoot 0 = 1 := by
    unfold coshRoot
    rw [tsum_eq_single 0]
    · simp
    · exact fun j hj => by rw [zero_pow hj,zero_div]
  have h := h₁.cexp.mul (h₃.comp 0 h₂)
  simp only [Function.comp_apply,Function.comp_def,Pi.mul_apply,zero_mul,mul_zero,add_zero,h₀] at h
  rw [show angularJ l q y d = _ from funext (angular_formula l hq hy d)]
  convert h using 1
  ring

private theorem coshRoot_norm (x : ℂ) : ‖coshRoot x‖ ≤ Real.exp ‖x‖ := by
  have h := NormedSpace.expSeries_div_hasSum_exp ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at h
  exact (Summable.of_norm_bounded h.summable
    (coshRoot_bound (x := x) le_rfl)).hasSum.norm_le_of_bounded h
      (coshRoot_bound le_rfl)

theorem angularJ_disk {l z : ℂ} {r q y d B : ℝ}
    (hl : ‖l‖ ≤ 2) (hr : r ≤ 1) (hz : ‖z‖ ≤ r)
    (hq : 0 ≤ q) (hy : y ∈ Icc (0:ℝ) B) (hd : 0 ≤ d) :
    ‖angularJ l q y d z‖ ≤
      Real.exp (l.re*q/2 + r*(B+d+q) + 8*B*r*q) := by
  have hr' := (norm_nonneg _).trans hz
  have h₁ := hy.1
  have h₂ := hy.2
  have h₃ := h₁.trans h₂
  have ht : ‖(y:ℂ)+d-q‖ ≤ B+d+q := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [Complex.norm_real,Real.norm_of_nonneg h₁,Real.norm_of_nonneg hq,
      Real.norm_of_nonneg hd]
    linarith
  have hu : ‖(1:ℂ)-z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [angular_formula l hq h₁,norm_mul,Complex.norm_exp,mul_add,add_div,
    Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left (coshRoot_norm _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  refine add_le_add (add_le_add_right ((Complex.re_le_norm _).trans ?_) _) ?_
  · rw [norm_div,Complex.norm_two,norm_mul,norm_mul]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hl (mul_le_mul hz ht (norm_nonneg _) hr') (by positivity)
        (by positivity)) (by norm_num)).trans_eq (by ring)
  · simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq,
      Real.norm_of_nonneg h₁]
    calc
      _ ≤ (2:ℝ)^2 * (q*B*r*2) := by gcongr
      _ = _ := by ring

end CLRT.ABC
