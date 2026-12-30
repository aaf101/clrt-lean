module

public import CLRT.AngularFinite
public import CLRT.SingularityPositiveDef
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated integration of the angular derivative

In `lem:angular` each normalized derivative lowers the power at
zero by one. The finite part accounts for this last step exactly.
All remaining endpoint contributions are at the upper limit.
-/

@[expose] public section
noncomputable section
open Set Finset Filter Topology
namespace CLRT.Kummer

/-- `lem:angular`. The function left after differentiating
x^(s+j−1) f(x) j times and removing x^(s−1). -/
def iterD (s : ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  match j with
  | 0 => f
  | k+1 => fun x => s * iterD (s+1) k f x + x * deriv (iterD (s+1) k f) x

variable {s z x : ℂ} {v : ℝ} {f : ℂ → ℂ}

theorem iterD_zero (s : ℂ) (f : ℂ → ℂ) : iterD s 0 f = f := by rw [iterD]

theorem iterD_succ (s : ℂ) (j : ℕ) (f : ℂ → ℂ) :
    iterD s (j+1) f =
      fun x => s * iterD (s+1) j f x + x * deriv (iterD (s+1) j f) x := by rw [iterD]

/-- `lem:angular`. The normalized derivatives preserve analyticity. -/
theorem iterD_analytic (s : ℂ) (j : ℕ) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (iterD s j f) x := by
  induction j generalizing s with
  | zero => rwa [iterD_zero]
  | succ j ih =>
    rw [iterD_succ]
    exact (analyticAt_const.mul (ih _)).add (analyticAt_id.mul (ih _).deriv)

private theorem euler_at_zero (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z * deriv f z) 0 = n * iteratedDeriv n f 0 := by
  rcases n with _|n
  · simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt, sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero, ite_eq_left rfl, mul_one, Nat.choose_one_right,
      Nat.succ_sub_one, ← iteratedDeriv_succ']
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
  · exact fun h => (h (mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ n)))).elim

private theorem step_coeff (s : ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    Singularity.coeff (fun z : ℂ => s*f z + z*deriv f z) 0 n =
      (s+n) * Singularity.coeff f 0 n := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z * deriv f z) 0 := analyticAt_id.mul hf.deriv
  have hs : AnalyticAt ℂ (fun z : ℂ => s * f z) 0 := analyticAt_const.mul hf
  rw [Singularity.coeff,iteratedDeriv_fun_add hs.contDiffAt hi.contDiffAt,
    iteratedDeriv_const_mul_field,euler_at_zero hf,Singularity.coeff]
  ring

/-- `lem:angular`. Each normalized derivative multiplies the Taylor
coefficient of order n by a rising factorial. -/
theorem iterD_coeff (s : ℂ) (j : ℕ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    Singularity.coeff (iterD s j f) 0 n =
      (ascPochhammer ℂ j).eval (s+n) * Singularity.coeff f 0 n := by
  induction j generalizing s with
  | zero => simp [iterD_zero]
  | succ j ih =>
    rw [iterD_succ, step_coeff _ (iterD_analytic _ _ hf), ih,
      show s+1+n = s+n+1 by ring, ← mul_assoc, ascPochhammer_eval_succ,
      ascPochhammer_succ_eval]

/-- `lem:angular`. The normalized operator is exactly the quotient
of the iterated derivative by the singular power, on the slit plane. -/
theorem iterD_power (s : ℂ) (j : ℕ) (hf : AnalyticAt ℂ f x)
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv j (fun y : ℂ => y^(s+j-1) * f y) x = x^(s-1) * iterD s j f x := by
  induction j generalizing s x with
  | zero => simp [iterD_zero]
  | succ j ih =>
    have he : iteratedDeriv j (fun y : ℂ => y^(s+↑(j+1:ℕ)-1) * f y) =ᶠ[𝓝 x]
        fun y => y^s * iterD (s+1) j f y := by
      filter_upwards [hf.eventually_analyticAt, Complex.isOpen_slitPlane.mem_nhds hx] with y hy hy'
      rw [Nat.cast_succ,show s+(j+1)-1 = s+1+j-1 by ring, ih _ hy hy',add_sub_cancel_right]
    have hd := (((hasDerivAt_id' x).cpow_const (c := s) hx).fun_mul
      (iterD_analytic (s+1) j hf).differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ,he.deriv_eq,hd,iterD_succ]
    have hne := Complex.slitPlane_ne_zero hx
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
    field_simp

private theorem finite_step (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (z : ℂ) (j : ℕ) (hf : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ f (x:ℂ)) :
    finitePart s v (fun x => Complex.exp (-z*x) * iterD s (j+1) f x) =
      (v:ℂ)^s * Complex.exp (-z*v) * iterD (s+1) j f v +
        z * finitePart (s+1) v (fun x => Complex.exp (-z*x) * iterD (s+1) j f x) := by
  let G := iterD (s+1) j f
  have hG (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) : AnalyticAt ℂ G x := iterD_analytic _ _ (hf _ hx)
  have hc : ContinuousOn (fun x : ℝ => deriv G x) (Icc (0:ℝ) v) :=
    fun x hx => ((hG x hx).deriv.continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have ha : ContinuousOn (fun x : ℝ => Complex.exp (-z*x) * G x) (Icc (0:ℝ) v) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Complex.exp (-z*x)) (Icc 0 v)).mul
      (fun x hx => ((hG x hx).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt)
  have hr : 0 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  rw [iterD_succ,finitePart_eq_integral hr hv ha]
  have h := finitePart_ibp hs h₀ hv z (g := fun x : ℝ => G x)
    (fun x hx => (hG x hx).differentiableAt.hasDerivAt.comp_ofReal) hc
  simpa only [G, add_sub_cancel_right, mul_assoc] using h

/-- `lem:angular`. Repeated integration by parts for each term in the
hyperbolic-cosine expansion, with every upper endpoint term explicit.
The last finite part is an ordinary integral when j is positive. -/
theorem iterD_finitePart (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (z : ℂ) (j : ℕ) (hf : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ f (x:ℂ)) :
    finitePart s v (fun x => Complex.exp (-z*x) * iterD s j f x) =
      z^j * finitePart (s+j) v (fun x => Complex.exp (-z*x) * f x) +
        ∑ i ∈ range j, z^i * (v:ℂ)^(s+i) * Complex.exp (-z*v) *
          iterD (s+i+1) (j-i-1) f v := by
  induction j generalizing s with
  | zero => simp [iterD_zero]
  | succ j ih =>
    have hr : 0 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
    have hn : s+1 ≠ 0 := by intro h; simp [h] at hr
    rw [finite_step hs h₀ hv z j hf, ih (by linarith) hn, sum_range_succ',
      Nat.cast_succ, show s+(j+1) = s+1+j by ring, pow_succ', mul_add, ← mul_assoc,
      Finset.mul_sum]
    simp only [Nat.cast_zero,add_zero,pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_one]
    have he (i : ℕ) :
        z * (z^i * (v:ℂ)^(s+1+i) * Complex.exp (-z*v) *
          iterD (s+1+i+1) (j-i-1) f v) =
        z^(i+1) * (v:ℂ)^(s+↑(i+1:ℕ)) * Complex.exp (-z*v) *
          iterD (s+↑(i+1:ℕ)+1) (j+1-(i+1)-1) f v := by
      rw [Nat.cast_succ, show s+(i+1) = s+1+i by ring, Nat.succ_sub_succ_eq_sub, pow_succ']
      ring
    simp_rw [he]
    ring

end CLRT.Kummer
