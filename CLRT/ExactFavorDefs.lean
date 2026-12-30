module

public import CLRT.FavorField
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The specified low-dimensional fields and their envelopes in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor
variable {x y a b B r t z : ℝ} {n ν J : ℕ}

/-- The auxiliary function for ν=1,2 in `sec:angular`. -/
def h : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => 2 - √(width t x)
  | _+1, t, x => 2 - Real.log (width t x)

/-- Scalar factor of the field along the tangent gradient in `sec:angular`. -/
def G : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => g 0 t x / h 0 t x
  | 1, t, x => (2 * g 2 t x) / h 1 t x
  | n+2, t, x => g (n+2) t x

/-- Envelope in `sec:angular`, with ν=n+1. -/
def envelope : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => P 0 t x
  | 1, t, x => scale t *
      (1 + 1/(width t x * h 1 t x ^ 2) + scale t/(width t x ^ 2 * h 1 t x))
  | n+2, t, x => P (n+2) t x

theorem h_zero (ht : 2 ≤ t) (_hx : x ∈ Icc (-1:ℝ) 1) :
    h 0 t x ∈ Icc (1/2:ℝ) 2 := by
  have hd : width t x ≤ (3/2)^2 := by
    unfold width; linarith [(scale_mem ht).2, sq_nonneg x]
  rw [h]
  constructor <;> linarith [sqrt_le_iff.mpr ⟨by norm_num,hd⟩,sqrt_nonneg (width t x)]


theorem h_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) : 1 ≤ h 1 t x := by
  have hd : width t x ≤ 2 := by unfold width; linarith [(scale_mem ht).2, sq_nonneg x]
  rw [h]
  linarith [Real.log_le_sub_one_of_pos (width_pos ht hx)]

theorem G_smooth (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ (G n t) x := by
  have hd := width_pos ht hx
  have hp : 0 < t := by linarith
  have ha : 0 < 2 - √(width t x) := (by norm_num : (0:ℝ) < 1/2).trans_le (h_zero ht hx).1
  have hb : 0 < 2 - Real.log (width t x) := zero_lt_one.trans_le (h_one ht hx)
  have hw : ContDiff ℝ ∞ (width t) := by unfold width;fun_prop
  rcases n with _|_|n <;> change ContDiffAt ℝ ∞ (fun u => G _ t u) x <;>
    simp only [G,g,h] <;> fun_prop (disch := positivity)


theorem G_odd (n : ℕ) (t x : ℝ) : G n t (-x) = -G n t x := by
  rcases n with _|_|n <;> simp [G,h,g_odd,width,neg_div]


theorem G_measurable (n : ℕ) : Measurable (Function.uncurry (G n)) := by
  change Measurable (fun p : ℝ × ℝ => G n p.1 p.2)
  rcases n with _|_|n <;> simp only [G,g,h,width,scale] <;> fun_prop


private theorem h_deriv (ht : 2 ≤ t) (hd : 0 < width t x) :
    HasDerivAt (h 0 t) (t*g 0 t x) x ∧ HasDerivAt (h 1 t) (t*(2*g 2 t x)) x := by
  have hp : 0 < t := by linarith
  have hw : HasDerivAt (width t) (-2*x) x := by
    convert ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).add_const (scale t)) using 1
    · rfl
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  constructor
  · convert (hw.sqrt hd.ne').const_sub 2 using 1
    · rfl
    rw [g]; field_simp
  · convert (hw.log hd.ne').const_sub 2 using 1
    · rfl
    rw [g]; field_simp


/-- The printed ν=1 and ν=2 profiles are the rescaled gradients
of the logarithms in `sec:angular`. -/
theorem G_log (n : ℕ) (hn : n ≤ 1) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fun y => Real.log (h n t y)) (t * G n t x) x := by
  rcases n with _|_|n
  · rw [G,← mul_div_assoc]
    exact (h_deriv ht (width_pos ht hx)).1.log ((by norm_num : (0:ℝ) < 1/2).trans_le (h_zero ht hx).1).ne'
  · rw [G,← mul_div_assoc]
    exact (h_deriv ht (width_pos ht hx)).2.log (zero_lt_one.trans_le (h_one ht hx)).ne'
  · exact False.elim ((by omega : ¬ n+2 ≤ 1) hn)


theorem deriv_h (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    (deriv (h 0 t) =ᶠ[𝓝 x] fun u => t*g 0 t u) ∧
    (deriv (h 1 t) =ᶠ[𝓝 x] fun u => t*(2*g 2 t u)) := by
  have hw : Continuous (width t) := by unfold width;fun_prop
  have hm := hw.continuousAt.eventually (lt_mem_nhds (width_pos ht hx))
  constructor
  · filter_upwards [hm] with u hu using (h_deriv ht hu).1.deriv
  · filter_upwards [hm] with u hu using (h_deriv ht hu).2.deriv

/-- Both negative spherical Laplacians appearing in `sec:angular`. -/
theorem laplacian (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    negDiv 0 (deriv (h 0 t)) x =
      scale t * x^2 / (width t x * √(width t x)) - (1-x^2)/√(width t x) ∧
    negDiv 1 (deriv (h 1 t)) x =
      4 * scale t * x^2 / (width t x)^2 - 2*(1-x^2)/width t x := by
  obtain ⟨h₀,h₁⟩ := deriv_h ht hx
  constructor
  · have hg := ((g_diff 0 ht hx).hasDerivAt.const_mul t).deriv
    rw [negDiv,h₀.eq_of_nhds,h₀.deriv_eq,hg]
    have he := negDiv_zero ht hx
    unfold negDiv at he
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  · have hg := (((g_diff 2 ht hx).hasDerivAt.const_mul 2).const_mul t).deriv
    rw [negDiv,h₁.eq_of_nhds,h₁.deriv_eq,hg]
    have he := negDiv_high 0 ht hx
    simp only [negDiv,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add] at he ⊢
    have ht' : 0 < t := by linarith
    have hd := width_pos ht hx
    have hu : t*x*g 2 t x = x^2/width t x := by rw [g]; field_simp
    simp only [div_eq_mul_inv] at hu he ⊢
    linarith only [hu,he]


private theorem log_divergence {f u : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (h₀ : 0 < u x) (hu : deriv u =ᶠ[𝓝 x] fun y => t*f y)
    (hu' : HasDerivAt u (t*f x) x) :
    t * negDiv n (fun y => f y / u y) x =
      t^2 * (f x / u x)^2 * (1-x^2) + negDiv n (deriv u) x / u x := by
  have hg := (hf.hasDerivAt.div hu' h₀.ne').deriv
  rw [negDiv,negDiv,hu.deriv_eq,(hf.hasDerivAt.const_mul t).deriv,hu.eq_of_nhds]
  change t * (_ - _ * deriv (f/u) x) = _
  rw [hg]
  field_simp
  ring


/-- The negative divergence of the logarithmic gradient in `sec:angular`. -/
theorem divergence (n : ℕ) (hn : n ≤ 1) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t * negDiv n (G n t) x =
      t^2 * G n t x^2 * (1-x^2) + negDiv n (deriv (h n t)) x / h n t x := by
  obtain ⟨hu,hv⟩ := h_deriv ht (width_pos ht hx)
  obtain ⟨hr,hs⟩ := deriv_h ht hx
  rcases n with _|_|n
  · exact log_divergence (g_diff 0 ht hx)
      ((by norm_num : (0:ℝ) < 1/2).trans_le (h_zero ht hx).1) hr hu
  · exact log_divergence ((g_diff 2 ht hx).const_mul 2)
      (zero_lt_one.trans_le (h_one ht hx)) hs hv
  · omega

end CLRT.ExactFavor
