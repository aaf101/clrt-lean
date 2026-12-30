module

public import CLRT.AnnulusHullRadial
public import CLRT.FirstLimitCritical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential control of the clipped angular kernel in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

open MeasureTheory Real
open Conditional (gaussian)
namespace Expansion
variable {n : ℕ} {α : ℝ} {f : ℝ → ℝ}

theorem kernel_clip (a : ℝ) (f : ℝ → ℝ) (p : Point) (z : Noise n) :
    kernel a (fun t => max (f t) 0) p z = max (kernel a f p z) 0 := by
  simp only [kernel,base,mul_max_of_nonneg _ _ (exp_pos _).le,
    max_mul_of_nonneg _ _ (cosh_pos _).le,mul_zero,zero_mul]

theorem clip_integrable (n : ℕ) (a : ℝ) (hf : Supported f) (p : Point) :
    Integrable (kernel a (fun x => max (f x) 0) p) (gaussian (0:Noise n)) := by
  rw [funext (kernel_clip a f p)]
  exact (mix_integrable n a hf p).sup (integrable_const 0)

private theorem point_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (B X w : ℝ) :
    boundary (point n α B X w) ≤ knownCritical n α 0 := by
  have ht : 0 < knownCritical n α ((B*X)^2) :=
    FirstOrder.cutoff_positive (n+1) hα _
  have hu : knownCritical n α ((B*X)^2) ≤ knownCritical n α 0 :=
    FirstOrder.cutoff_upper (n+1) hα _
  unfold boundary point trial h x u
  apply le_trans _ hu
  exact mul_le_of_le_one_right ht.le (sub_le_self _ (by positivity))


private theorem angular_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (a B X w : ℝ) (y : Noise n) :
    cosh (a*√(boundary (point n α B X w)) * (X+y 0)/radius (point n α B X w) y)
      ≤ cosh (a * √(knownCritical n α 0)) := by
  let p := point n α B X w
  have hr : 0 ≤ radius p y := sqrt_nonneg _
  have he : |X+y 0| ≤ radius p y := by
    simpa [shifted,radius,p,point,x] using
      (norm_le_pi_norm (shifted p y) 0).trans (sup_norm_le_sqrt _)
  rw [cosh_le_cosh,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg hr]
  rcases hr.eq_or_lt with hn|hp
  · rw [show radius (point n α B X w) y = 0 from hn.symm,div_zero]
    positivity
  rw [div_le_iff₀ hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (point_bound n hα B X w)) (abs_nonneg _)) he
      (abs_nonneg _) (by positivity)

private theorem noise_bound (a X w : ℝ) (hX : X ∈ Icc (1/2:ℝ) 3)
    (hw : w ∈ Icc (0:ℝ) (1/16)) (z : Noise n) {r : ℝ} (hr : 1 ≤ r) :
    cosh (a*√w*X*z 1/r) ≤ exp (3*|a| * (1+‖z‖)) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hx : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1/2).trans hX.1
  have hu : √w ≤ 1 := sqrt_le_one.mpr (hw.2.trans (by norm_num))
  have hz : |z 1| ≤ 1+‖z‖ := (norm_le_pi_norm z 1).trans (by linarith)
  have hcosh (t : ℝ) : cosh t ≤ exp |t| := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (le_abs_self t),exp_le_exp.mpr (neg_le_abs t)]
  apply (hcosh _).trans
  rw [exp_le_exp,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_pos hp,abs_of_nonneg hx,abs_of_nonneg (sqrt_nonneg _)]
  apply (div_le_self (by positivity) hr).trans
  have h := hX.2
  rw [mul_comm 3]
  exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hu)
    h hx (abs_nonneg _)) hz (abs_nonneg _) (by positivity)


private def majorant (n : ℕ) (α a : ℝ) (z : Noise n) :=
  exp (-(a^2)/2) * cosh (a * √(knownCritical n α 0)) * exp (3*|a| * (1+‖z‖))

private theorem majorant_int (n : ℕ) (α a : ℝ) :
    Integrable (majorant n α a) (gaussian 0) := by
  unfold majorant
  simpa only [pow_zero,mul_one] using
    (exp_envelope (n+2) (3*|a|) 0).const_mul (exp (-(a^2)/2)*cosh (a*√(knownCritical n α 0)))

private theorem small_kernel (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a B X w : ℝ)
    (hX : X ∈ Icc (1/2:ℝ) 3) (hw : w ∈ Icc (0:ℝ) (1/16))
    (hf : Function.support f ⊆ Icc (1:ℝ) 2) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ r, |f r| ≤ K) (z : Noise n) :
    ‖kernel a f (point n α B X w) z‖ ≤ K * majorant n α a z := by
  let p := point n α B X w
  let y := u p • z
  by_cases hn : f (radius p y) = 0
  · unfold kernel base
    rw [show f (radius (point n α B X w) (u (point n α B X w) • z)) = 0 from hn,
      mul_zero,zero_mul,zero_mul,norm_zero]
    exact mul_nonneg hK (mul_nonneg
      (mul_nonneg (exp_pos _).le (cosh_pos _).le) (exp_pos _).le)
  have hr := (hf hn).1
  rw [kernel,base,norm_mul,norm_mul,norm_mul,norm_of_nonneg (exp_pos _).le,
    norm_of_nonneg (cosh_pos _).le,norm_of_nonneg (cosh_pos _).le,
    Real.norm_eq_abs,majorant,← mul_assoc,← mul_assoc,mul_comm K]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le)
    (angular_bound n hα a B X w y) (cosh_pos _).le (by positivity))
    (noise_bound a X w hX hw z hr) (cosh_pos _).le
    (mul_nonneg (by positivity) (cosh_pos _).le)


private theorem clip_mix (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a B X w : ℝ)
    (hX : X ∈ Icc (1/2:ℝ) 3) (hw : w ∈ Icc (0:ℝ) (1/16))
    (hf : RegularBump f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ r, max (-f r) 0 ≤ K) :
    |mix n a (fun r => max (f r) 0) (point n α B X w) -
      mix n a f (point n α B X w)| ≤ K * ∫ z, majorant n α a z ∂gaussian 0 := by
  let p := point n α B X w
  let g := fun r => max (f r) 0 - f r
  have hs : Function.support g ⊆ Icc (1:ℝ) 2 := by
    intro r hr
    apply hf.support
    intro h
    exact hr (by simp [g,h])
  have hg (r : ℝ) : |g r| ≤ K := by
    rw [show g r = max (-f r) 0 from by
      rw [show g r = max (f r) 0 - f r from rfl,← max_sub_sub_right,
        sub_self,zero_sub,max_comm],abs_of_nonneg (le_max_right _ _)]
    exact hb _
  rw [mix,mix,← integral_sub (clip_integrable n a (regular_supported hf) p)
    (mix_integrable n a (regular_supported hf) p),← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((majorant_int _ _ _).const_mul K)
  filter_upwards with z
  have he : kernel a (fun r => max (f r) 0) p z - kernel a f p z = kernel a g p z := by
    simp only [kernel,base,g,mul_sub,sub_mul]
  rw [he]
  exact small_kernel n hα a B X w hX hw hs hK hg z


/-- `sec:rapid`, F.2. Removing the negative part of a signed bump has a
uniform cost proportional to its supremum over all radii. -/
theorem clip_control (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, RegularBump f → ∀ K : ℝ, 0 ≤ K →
      (∀ r, max (-f r) 0 ≤ K) → ∀ B : ℝ, ∀ X ∈ Icc (1/2:ℝ) 3,
      ∀ w ∈ Icc (0:ℝ) (1/16),
      |A n α a (fun r => max (f r) 0) B X w - A n α a f B X w| ≤ C*K := by
  let M := ∫ z, majorant n α a z ∂gaussian 0
  refine ⟨2*|M|+1,by positivity,?_⟩
  intro f hf K hK hb B X hX w hw
  have h₁ := clip_mix n hα a B X w hX hw hf hK hb
  have h₂ := clip_mix n hα a B X 0 hX ⟨le_rfl,by norm_num⟩ hf hK hb
  rw [A,A,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  refine (add_le_add h₁ h₂).trans ?_
  change K*M+K*M ≤ _
  nlinarith only [hK,mul_le_mul_of_nonneg_left (le_abs_self M) hK]

end Expansion
end CLRT.Annulus
