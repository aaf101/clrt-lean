module

public import CLRT.LaplaceLT
public import CLRT.LaplaceRegular

/-! Repeated integration by parts and the uniform endpoint error in Lemma `lem:cal`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
namespace CLRT.Laplace

variable {D : ℝ} {U K : Set ℂ} {F : ℂ → ℂ → ℂ}

private theorem real_segment (hD : D ∈ Ioo (0:ℝ) 1) :
    MapsTo Complex.ofReal (uIcc 0 D) (ball 0 1) := by
  rw [uIcc_of_le hD.1.le]
  intro r hr
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2.trans_lt hD.2

/-- A single integration by parts, retaining the endpoint at D. -/
theorem LT_parts_step (hD : D ∈ Ioo (0:ℝ) 1) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (x : ℝ) :
    (x:ℂ) * LT x D f - f 0 - LT x D (deriv f) =
      -(Complex.exp (-(x:ℂ)*D) * f D) := by
  have hu (r : ℝ) (_ : r ∈ uIcc (0:ℝ) D) :
      HasDerivAt (fun t : ℝ => Complex.exp (-(x:ℂ)*t)) (-(x:ℂ)*Complex.exp (-(x:ℂ)*r)) r := by
    simpa only [Complex.ofReal_one, mul_one, mul_comm (Complex.exp _)] using
      (((hasDerivAt_id' r).ofReal_comp.const_mul (-(x:ℂ))).cexp)
  have hv (r : ℝ) (hr : r ∈ uIcc (0:ℝ) D) :
      HasDerivAt (fun t : ℝ => f t) (deriv f r) r :=
    (hf _ (real_segment hD hr)).differentiableAt.hasDerivAt.comp_ofReal
  have hvc : ContinuousOn (fun r : ℝ => deriv f r) (uIcc 0 D) :=
    hf.deriv.continuousOn.comp Complex.continuous_ofReal.continuousOn (real_segment hD)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun r => -(x:ℂ)*Complex.exp (-(x:ℂ)*r)) (v' := fun r => deriv f r)
    hu hv (Continuous.intervalIntegrable (by fun_prop) _ _) hvc.intervalIntegrable
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    mul_assoc (-(x:ℂ)), intervalIntegral.integral_const_mul] at hi
  unfold LT
  rw [hi]
  ring

private theorem step_bound (hD : D ∈ Ioo (0:ℝ) 1) (hF : Regular U (ball 0 1) F)
    (hk : IsCompact K) (hK : K ⊆ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ c ∈ K, ∀ x : ℝ,
      ‖(x:ℂ) * LT x D (F c) - F c 0 - LT x D (deriv (F c))‖ ≤
        B * Real.exp (-D*x) := by
  have hD' := real_segment hD (right_mem_uIcc (a := 0) (b := D))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ((hF.left _ hD').continuousOn.mono hK)
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro c hc x
  rw [LT_parts_step hD (hF.right c (hK hc)), norm_neg, norm_mul, Complex.norm_exp,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    show -x*D = -D*x by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB c hc).trans (le_max_right _ _)) (Real.exp_pos _).le

/-- Lemma `lem:cal`. Integrating n+1 times by parts leaves only
the nth derivative at zero and the transformed (n+1)st derivative,
up to the exponentially small endpoint terms. The constant is uniform
over the compact set of cutoff parameters. -/
theorem LT_parts (hD : D ∈ Ioo (0:ℝ) 1) (hF : Regular U (ball 0 1) F)
    (hk : IsCompact K) (hK : K ⊆ U) (n : ℕ)
    (hzero : ∀ c ∈ K, ∀ j < n, iteratedDeriv j (F c) 0 = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ c ∈ K, ∀ x : ℝ, 1 ≤ x →
      ‖(x:ℂ)^(n+1)*LT x D (F c) - iteratedDeriv n (F c) 0 -
        LT x D (iteratedDeriv (n+1) (F c))‖ ≤ M*x^(n+1)*Real.exp (-D*x) := by
  induction n with
  | zero =>
    obtain ⟨B,hB,h⟩ := step_bound hD hF hk hK
    refine ⟨B,hB,?_⟩
    intro c hc x hx
    simp only [zero_add, pow_one, iteratedDeriv_zero, iteratedDeriv_one]
    exact (h c hc x).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hx)
      (Real.exp_pos _).le)
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih fun c hc j hj => hzero c hc j (Nat.lt_succ_of_lt hj)
    obtain ⟨B,hB,hb⟩ := step_bound hD (hF.iterated (n+1)) hk hK
    refine ⟨A+B,add_pos hA hB,?_⟩
    intro c hc x hx
    have h₀ := hzero c hc n (Nat.lt_succ_self _)
    have hi := ha c hc x hx
    rw [h₀, sub_zero] at hi
    let g := iteratedDeriv (n+1) (F c)
    have hj : ‖(x:ℂ)*LT x D g - g 0 - LT x D (deriv g)‖ ≤ B*Real.exp (-D*x) :=
      hb c hc x
    have he : (x:ℂ)^(n+1+1)*LT x D (F c) - g 0 - LT x D (deriv g) =
        x*((x:ℂ)^(n+1)*LT x D (F c) - LT x D g) +
          ((x:ℂ)*LT x D g - g 0 - LT x D (deriv g)) := by ring
    have hx' : 0 ≤ x := zero_le_one.trans hx
    rw [iteratedDeriv_succ (n := n+1), he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx']
    refine (add_le_add (mul_le_mul_of_nonneg_left hi hx') hj).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le (one_le_pow₀ hx)) (Real.exp_pos _).le)

end CLRT.Laplace
