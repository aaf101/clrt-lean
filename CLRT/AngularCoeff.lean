module

public import CLRT.KummerODETransform
public import CLRT.SingularityIntegral
public import CLRT.AngularCoeffBinom
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The analytic coefficient in the angular expansion

Apply Kummer's transformation, then integrate Taylor coefficients of
the transformed series against counting measure. Uniform convergence on
a complex disk justifies the interchange, including at parameters where
some rising factorials vanish.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
namespace CLRT.Kummer

private theorem one_sub_slit {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) :
    1-x ∈ Complex.slitPlane := by
  rw [mem_ball, dist_zero_right] at hx
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hx)

private theorem disk_power (q : ℂ) :
    AnalyticOnNhd ℂ (fun x : ℂ => (1-x)^(-q)) (ball (0:ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro x hx
  exact (((hasDerivAt_id' x).const_sub 1).cpow_const
    (c := -q) (one_sub_slit hx)).differentiableAt.differentiableWithinAt

private theorem iter_power (q : ℂ) (j : ℕ) (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) :
    iteratedDeriv j (fun y : ℂ => (1-y)^(-q)) x =
      (ascPochhammer ℂ j).eval q * (1-x)^(-q-j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have he : iteratedDeriv j (fun y : ℂ => (1-y)^(-q)) =ᶠ[𝓝 x]
        (fun y : ℂ => (ascPochhammer ℂ j).eval q * (1-y)^(-q-j)) :=
      Eventually.mono (isOpen_ball.mem_nhds hx) ih
    have hd := (((hasDerivAt_id' x).const_sub 1).cpow_const
      (c := -q-j) (one_sub_slit hx)).const_mul ((ascPochhammer ℂ j).eval q)
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, ascPochhammer_succ_eval, Nat.cast_succ,
      ← sub_sub]
    ring

private def term (p q X : ℂ) (i : ℕ) (x : ℂ) :=
  Complex.exp X * (coeff q i * (-X)^i) * (1-x)^(-(p+1/2-i))

private theorem term_expand (p q X : ℂ) (i : ℕ) (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) :
    term p q X i x =
      (1-x)^(-(p+1/2)) * Complex.exp X * (coeff q i * (-X*(1-x))^i) := by
  rw [term, show -(p+1/2-i) = -(p+1/2)+i by ring, Complex.cpow_add _ _
    (Complex.slitPlane_ne_zero (one_sub_slit hx)), Complex.cpow_natCast, mul_pow]
  ring

private theorem on_disk {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (1/2)) :
    x ∈ ball (0:ℂ) 1 := closedBall_subset_ball (by norm_num) hx

private theorem majorant (p q X : ℂ) :
    ∃ B : ℕ → ℝ, Integrable B Measure.count ∧
      ∀ i : ℕ, ∀ x ∈ closedBall (0:ℂ) (1/2), ‖term p q X i x‖ ≤ B i := by
  have ha := ((disk_power (p+1/2)).mono
    (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1))).continuousOn
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn ha
  let d := (1 + 2*‖q‖) * (2*‖X‖)
  refine ⟨fun i => C * ‖Complex.exp X‖ * (d^i / i.factorial),
    integrable_count_iff.mpr (((Real.summable_pow_div_factorial d).mul_left _).norm),?_⟩
  intro i x hx
  have hX : ‖-X*(1-x)‖ ≤ 2*‖X‖ := by
    rw [norm_mul, norm_neg, mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    rw [mem_closedBall, dist_zero_right] at hx
    linarith only [hx]
  rw [term_expand p q X i x (on_disk hx), norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
    (term_bound le_rfl hX i) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (hC x hx)) (norm_nonneg _))

private theorem integral_sum {f : ℕ → ℂ} {z : ℂ} (h : HasSum f z) :
    (∫ i, f i ∂Measure.count) = z := by
  rw [integral_countable (integrable_count_iff.mpr h.summable.norm)]
  simpa [Measure.real] using h.tsum_eq

private theorem sum_terms (p X : ℂ) (j : ℕ) (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) :
    (∫ i, term p (1/2-(p+j)) X i x ∂Measure.count) =
      (1-x)^(-p-1/2) * Complex.exp (X*x) * M (p+j) (X*(1-x)) := by
  have hm : HasSum (fun i => coeff (1/2-(p+j)) i * (-X*(1-x))^i)
      (M (1/2-(p+j)) (-X*(1-x))) := (summable_M _ _).hasSum
  rw [transform (p+j), ← mul_assoc, mul_assoc _ (Complex.exp (X*x)) (Complex.exp _),
    ← Complex.exp_add,
    show X*x + X*(1-x) = X by ring, ← neg_mul,
    show -p-1/2 = -(p+1/2) by ring]
  apply integral_sum
  exact (hm.mul_left _).congr_fun (fun i => term_expand _ _ _ _ _ hx)

private theorem coeff_term (p X : ℂ) (i j : ℕ) :
    Singularity.coeff (term p (1/2-(p+j)) X i) 0 j =
      binom p 0 j * (Complex.exp X * (coeff (1/2-p) i * (-X)^i)) := by
  unfold Singularity.coeff term
  rw [iteratedDeriv_const_mul_field,
    iter_power _ _ _ (mem_ball_self zero_lt_one), sub_zero, Complex.one_cpow, mul_one,
    coeff, coeff, binom, Nat.cast_zero, add_zero, ← sub_sub]
  have he := pochhammer_identity p i j
  generalize (ascPochhammer ℂ i).eval (1/2) * (i.factorial:ℂ) = d
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination Complex.exp X * (-X)^i * d⁻¹ * (j.factorial:ℂ)⁻¹ * he

/-- `lem:angular`. The normalized coefficient for a single power
after Kummer's transformation. -/
theorem angular_coeff (p X : ℂ) (j : ℕ) :
    Singularity.coeff
      (fun x : ℂ => (1-x)^(-p-1/2) * Complex.exp (X*x) * M (p+j) (X*(1-x))) 0 j =
      binom p 0 j * M p X := by
  let F := term p (1/2-(p+j)) X
  obtain ⟨B,hB,hbound⟩ := majorant p (1/2-(p+j)) X
  have hm (z : ℂ) : AEStronglyMeasurable (fun i => F i z) Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have ha (i : ℕ) : AnalyticOnNhd ℂ (F i) (closedBall 0 (1/2)) :=
    fun z hz => analyticAt_const.mul (disk_power _ _ (on_disk hz))
  have h := (Singularity.coeff_integral F hm (by norm_num : (0:ℝ) < 1/2)
    ha hB hbound j).2
  have he : (fun x => ∫ i, F i x ∂Measure.count) =ᶠ[𝓝 0]
      (fun x : ℂ => (1-x)^(-p-1/2) * Complex.exp (X*x) * M (p+j) (X*(1-x))) :=
    Eventually.mono (ball_mem_nhds _ zero_lt_one) (sum_terms p X j)
  rw [Singularity.coeff, ← he.iteratedDeriv_eq j, ← Singularity.coeff, ← h, transform p]
  apply integral_sum
  have hs : HasSum (fun i => coeff (1/2-p) i * (-X)^i) (M (1/2-p) (-X)) :=
    (summable_M _ _).hasSum
  exact ((hs.mul_left _).mul_left _).congr_fun (fun i => coeff_term p X i j)

/-- `lem:angular`. Specialization with p = s + m and n = m + j in
the indexing of the angular expansion. -/
theorem angular_coeff_shifted (s X : ℂ) (m j : ℕ) :
    Singularity.coeff (fun x : ℂ => (1-x)^(-(s+m)-1/2) * Complex.exp (X*x) *
      M (s + (m+j : ℕ)) (X*(1-x))) 0 j = binom s m j * M (s+m) X := by
  simpa only [binom,Nat.cast_zero,add_zero,Nat.cast_add,add_assoc] using
    angular_coeff (s+m) X j

end CLRT.Kummer
