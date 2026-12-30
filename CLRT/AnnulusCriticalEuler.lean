module

public import CLRT.AnnulusCriticalOperator
public import CLRT.AnnulusExpandTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Euler operators in the radial Taylor expansion in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

namespace Critical

def euler (U : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => U
  | j+1 => fun x => (1/2) * (x * deriv (euler U j) x) + (-(j:ℝ))*euler U j x

theorem euler_regular (h : RegularProfile ν U) (j : ℕ) : RegularProfile ν (euler U j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [euler]
    exact (ih.derivative.mulX.const_mul _).add (ih.const_mul _)


variable {v s : ℝ}

private theorem euler_derivative (h : ∀ j, ContDiff ℝ ∞ (euler U j)) (j : ℕ) (x v : ℝ)
    (hs : 0 < 1+s*v) :
    HasDerivAt (fun t => (v/(1+t*v))^j * euler U j (x*√(1+t*v)))
      ((v/(1+s*v))^(j+1) * euler U (j+1) (x*√(1+s*v))) s := by
  have hg := ((hasDerivAt_id' s).mul_const v).const_add 1
  have hr := ((hg.sqrt hs.ne').const_mul x)
  have hf := ((h j).differentiable (by simp) (x*√(1+s*v))).hasDerivAt.comp s hr
  have hl := ((hasDerivAt_const s v).div hg hs.ne').pow j
  have hd := hl.mul hf
  convert hd using 1
  · rfl
  simp only [Pi.pow_apply,Pi.div_apply,Function.comp_apply]
  rw [euler]
  generalize 1+s*v = a at hs ⊢
  have hh := sq_sqrt hs.le
  have ht := sqrt_pos.mpr hs
  have he : x * (1 * v / (2 * √a)) = v/a * (x*√a/2) := by
    field_simp
    rw [hh]
  rw [he]
  cases j with
  | zero => simp; ring
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ (v/a) (j+1), pow_succ (v/a) j]
    field_simp
    ring

theorem euler_eq (h : RegularProfile ν U) (j : ℕ) (x v : ℝ)
    (hs : 0 < 1+s*v) :
    iteratedDeriv j (fun t => U (x*√(1+t*v))) s =
      (v/(1+s*v))^j * euler U j (x*√(1+s*v)) := by
  induction j generalizing s with
  | zero => simp [euler]
  | succ j ih =>
    have he : iteratedDeriv j (fun t => U (x*√(1+t*v))) =ᶠ[𝓝 s]
        fun t => (v/(1+t*v))^j * euler U j (x*√(1+t*v)) := by
      filter_upwards [((continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        (lt_mem_nhds hs))] with t ht using ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (euler_derivative (fun i => (euler_regular h i).smooth) j x v hs).deriv


theorem euler_bound (h : RegularProfile ν U) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x > 0, ∀ v s : ℝ, 1/2 ≤ 1+s*v →
    |iteratedDeriv j (fun t => U (x*√(1+t*v))) s| * x^ν ≤ C * |v|^j := by
  obtain ⟨K,hK,hg⟩ := (euler_regular h j).uniform 0
  simp only [iteratedDeriv_zero,Nat.add_zero] at hg
  refine ⟨2^j*K*2^ν,by positivity,fun x hx v s hs => ?_⟩
  have ht : 0 < 1+s*v := by linarith
  rw [euler_eq h j x v ht,abs_mul,abs_pow]
  have hp : |v/(1+s*v)| ≤ 2*|v| := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg v)]
  have hq : x ≤ (x*√(1+s*v))*2 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hx.le (by
      have h₀ : 1/2 ≤ √(1+s*v) := le_sqrt_of_sq_le (by linarith)
      linarith)
  calc
    _ ≤ (2*|v|)^j * |euler U j (x*√(1+s*v))| * (x*√(1+s*v)*2)^ν := by gcongr
    _ = 2^j*(|euler U j (x*√(1+s*v))| * (x*√(1+s*v))^ν)*2^ν*|v|^j := by
      rw [mul_pow,mul_pow _ 2 ν]; ring
    _ ≤ _ := by gcongr; exact hg _ (by positivity)


def approximation (U : ℝ → ℝ) (N : ℕ) (x v : ℝ) :=
  ∑ j ∈ Finset.range (N+1), v^j * (euler U j x / j.factorial)

/-- Near the unshifted radius, the remainder is uniform over all positive radii.
The expansion is taken in squared radius, as allowed in `sec:rapid`. -/
theorem approx_local (h : RegularProfile ν U) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x > 0, ∀ v : ℝ, |v| ≤ 1/2 →
      |U (x*√(1+v)) - approximation U N x v| * x^ν ≤ C * |v|^(N+1) := by
  obtain ⟨K,hK,hg⟩ := euler_bound h (N+1)
  refine ⟨K/(N+1).factorial,by positivity,fun x hx v hv => ?_⟩
  let f := fun t => U (x*√(1+t*v))
  have hh : ∀ t ∈ Icc (0:ℝ) 1, 1/2 ≤ 1+t*v := by
    intro t ht
    nlinarith [(abs_le.mp hv).1,ht.1,ht.2]
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f t := by
    intro t ht
    have hs : 0 < 1+t*v := by linarith [hh t ht]
    exact h.smooth.contDiffAt.comp t (contDiffAt_const.mul
      ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).sqrt hs.ne'))
  have he : ∀ j, iteratedDeriv j f 0 = v^j * euler U j x := fun j => by
    simpa [f] using euler_eq h j x v (s:=0) (by simp)
  have h₀ := Expansion.taylor_bound N zero_le_one hc (C := K * |v|^(N+1) / x^ν)
    (fun t ht => (le_div_iff₀ (by positivity)).mpr (hg x hx v t (hh _ ht)))
  simp only [he,show f 1 = U (x*√(1+v)) by simp [f],one_pow,one_mul,mul_div_assoc,mul_one] at h₀
  apply (mul_le_mul_of_nonneg_right h₀ (pow_pos hx ν).le).trans
  exact le_of_eq (by field_simp)

end Critical
end CLRT.Annulus

