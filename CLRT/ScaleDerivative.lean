module
public import CLRT.LocalCompare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CLRT.Scale

private theorem derivative_single {k : ℕ} (j : Fin k) (x : Alt) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun t => Bdiff (sphereF j) x ((A^2,0),t))
      (deriv (sphereF j) ((A * radius x)^2)) (A^2) := by
  have hp : 0 < (A * radius x)^2 := sq_pos_of_pos (mul_pos hA (radius_pos _))
  have hh := (sphereF_hasDerivAt j 0 hp).differentiableAt.hasDerivAt
  have ha : HasDerivAt (fun t => x.a^2*t+x.b^2*A^2) (x.a^2) (A^2) := by
    simpa using ((hasDerivAt_id' (A^2)).const_mul (x.a^2)).add_const (x.b^2*A^2)
  have he : (A * radius x)^2 = x.a^2*A^2+x.b^2*A^2 := by
    rw [mul_pow,radius,Real.sq_sqrt (by positivity)]
    ring
  have hx := ((hh.comp_of_eq _ ha he).sub_const (sphereF j (x.b^2*A^2))).div_const (x.a^2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ x.ha.ne')] at hx
  simp only [Bdiff,likelihoodDiff,kernel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,add_zero,mul_zero,sub_zero,add_self_div_two]
  exact hx

/-- Appendix B.3. At q=A² and z=0 the observation coordinate x is d.
The derivative in x of W is precisely the scale normalizer N(A). -/
theorem mixAt_derivative (n : ℕ) (μ : FinitePrior Alt) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun t => mixAt n μ ((A^2,0),t)) (N (0:Fin (n+2)) A μ) (A^2) := by
  unfold mixAt N
  exact HasDerivAt.fun_sum (fun i _ =>
    (derivative_single 0 i.val hA).const_mul (μ.weight i))

end CLRT.Scale

