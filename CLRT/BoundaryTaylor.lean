module

public import CLRT.Region
public import CLRT.SphericalSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace CLRT

variable {F F₁ F₂ : ℝ → ℝ}

private theorem affine_derivative (h : ∀ y, HasDerivAt F (F₁ y) y) (u v s : ℝ) :
    HasDerivAt (fun t => F (u + t * v)) (F₁ (u + s * v) * v) s := by
  have hs : HasDerivAt (fun t : ℝ => u + t * v) v s := by
    simpa using ((hasDerivAt_id' s).mul_const v).const_add u
  exact (h _).comp s hs

private theorem first_integral (h : ∀ y, HasDerivAt F (F₁ y) y) (hc : Continuous F₁)
    (u v : ℝ) :
    F (u + v) = F u + v * ∫ s : ℝ in 0..1, F₁ (u + s * v) := by
  have hs (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => F (u + t * v)) (v * F₁ (u + s * v)) s := by
    rw [mul_comm v]
    exact affine_derivative h u v s
  have hi : Continuous (fun t : ℝ => v * F₁ (u + t * v)) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hs (hi.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at e
  simp only [one_mul, zero_mul, add_zero] at e
  linarith only [e]

private theorem second_integral (h : ∀ y, HasDerivAt F (F₁ y) y)
    (h₁ : ∀ y, HasDerivAt F₁ (F₂ y) y) (hc : Continuous F₂) (u v : ℝ) :
    F (u + v) = F u + v * F₁ u + v ^ 2 * ∫ s : ℝ in 0..1, (1 - s) * F₂ (u + s * v) := by
  have hs (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => F (u + t * v) + (1 - t) * v * F₁ (u + t * v))
        (v ^ 2 * ((1 - s) * F₂ (u + s * v))) s := by
    have hp := (((hasDerivAt_id' s).const_sub 1).mul_const v).mul
      (affine_derivative h₁ u v s)
    convert (affine_derivative h u v s).add hp using 1
    ring
  have hi : Continuous (fun t : ℝ => v ^ 2 * ((1 - t) * F₂ (u + t * v))) := by fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hs (hi.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at e
  simp only [one_mul, zero_mul, sub_self, sub_zero, add_zero] at e
  linarith only [e]

/-- The right side of `eq:taylor-real`, with the signs written separately. -/
def boundaryTaylor (F₁ F₂ : ℝ → ℝ) (a b x z q : ℝ) : ℝ :=
  let B := a ^ 2 * x + b ^ 2 * q
  let w := 2 * a * b * z
  x * (∫ s : ℝ in 0..1, F₁ (b ^ 2 * q + s * (a ^ 2 * x))) +
    2 * b ^ 2 * z ^ 2 *
      ((∫ s : ℝ in 0..1, (1 - s) * F₂ (B + s * w)) +
       (∫ s : ℝ in 0..1, (1 - s) * F₂ (B + s * (-w))))

/-- `eq:taylor-real`. The linear terms in the opposite displacements cancel. -/
theorem kernel_taylor_real (h : ∀ y, HasDerivAt F (F₁ y) y)
    (h₁ : ∀ y, HasDerivAt F₁ (F₂ y) y) (hc : Continuous F₂)
    {a : ℝ} (ha : a ≠ 0) (b x z q : ℝ) :
    (kernel F a b x z q - F (b ^ 2 * q)) / a ^ 2 = boundaryTaylor F₁ F₂ a b x z q := by
  have hc₁ : Continuous F₁ := continuous_iff_continuousAt.mpr fun y => (h₁ y).continuousAt
  have he := first_integral h hc₁ (b ^ 2 * q) (a ^ 2 * x)
  rw [add_comm (b ^ 2 * q) (a ^ 2 * x)] at he
  unfold kernel
  rw [sub_eq_add_neg (a ^ 2 * x + b ^ 2 * q) (2 * a * b * z),
    second_integral h h₁ hc _ (2 * a * b * z),
    second_integral h h₁ hc _ (-(2 * a * b * z)), he]
  unfold boundaryTaylor
  dsimp only
  field_simp
  ring

/-- `eq:taylor-real` in the coordinates used by `likelihoodDiff`. -/
theorem likelihoodDiff_taylor_real (h : ∀ y, HasDerivAt F (F₁ y) y)
    (h₁ : ∀ y, HasDerivAt F₁ (F₂ y) y) (hc : Continuous F₂)
    {a : ℝ} (ha : a ≠ 0) (b q z d : ℝ) :
    likelihoodDiff F a b q z d = boundaryTaylor F₁ F₂ a b (d + z ^ 2 / q) z q :=
  kernel_taylor_real h h₁ hc ha b (d + z ^ 2 / q) z q

private theorem triangle_integral (c : ℝ) :
    (∫ s : ℝ in 0..1, (1 - s) * c) = c / 2 := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  norm_num
  ring

/-- The axis value in the display immediately before `eq:taylor-real`. -/
theorem boundaryTaylor_zero (F₁ F₂ : ℝ → ℝ) (b x z q : ℝ) :
    boundaryTaylor F₁ F₂ 0 b x z q =
      x * F₁ (b ^ 2 * q) + 2 * b ^ 2 * z ^ 2 * F₂ (b ^ 2 * q) := by
  simp only [boundaryTaylor, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero,
    zero_add, neg_zero, intervalIntegral.integral_const, sub_zero, one_smul, triangle_integral]
  ring

/-- The integral formula is jointly continuous, including on the axis. -/
theorem continuous_boundaryTaylor (hc₁ : Continuous F₁) (hc₂ : Continuous F₂) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      boundaryTaylor F₁ F₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold boundaryTaylor
  dsimp only
  refine Continuous.add (Continuous.mul (by fun_prop) ?_)
    (Continuous.mul (by fun_prop) (Continuous.add ?_ ?_))
  all_goals
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop

/-- The locally uniform limit following `eq:taylor-real`. The four remaining
coordinates, in order, are b, x, z and q. The limit is two-sided. -/
theorem kernel_taylor_axis (h : ∀ y, HasDerivAt F (F₁ y) y)
    (h₁ : ∀ y, HasDerivAt F₁ (F₂ y) y) (hc : Continuous F₂) :
    TendstoLocallyUniformly
      (fun a (p : ℝ × ℝ × ℝ × ℝ) =>
        (kernel F a p.1 p.2.1 p.2.2.1 p.2.2.2 - F (p.1 ^ 2 * p.2.2.2)) / a ^ 2)
      (fun p => p.2.1 * F₁ (p.1 ^ 2 * p.2.2.2) +
        2 * p.1 ^ 2 * p.2.2.1 ^ 2 * F₂ (p.1 ^ 2 * p.2.2.2))
      (𝓝[≠] (0 : ℝ)) := by
  have hc₁ : Continuous F₁ := continuous_iff_continuousAt.mpr fun y => (h₁ y).continuousAt
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro p
  have ht := (continuous_boundaryTaylor hc₁ hc).tendsto (0, p)
  have hlim := ht.comp (tendsto_const_nhds (x := (0 : ℝ)) |>.prodMk_nhds
    (tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝 p)))
  rw [nhds_prod_eq] at ht
  have joint := hlim.prodMk_nhds (ht.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl))
  refine (joint.mono_right (nhds_le_uniformity _)).congr' ?_
  have hn : ∀ᶠ a in 𝓝[≠] (0 : ℝ), a ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hn.prod_inl (𝓝 p)] with y hy
  exact Prod.ext (boundaryTaylor_zero F₁ F₂ _ _ _ _)
    (kernel_taylor_real h h₁ hc hy _ _ _ _).symm

/-- The restriction of the entire spherical transform to the real line.
Unlike the square-root representation, it is smooth through zero. -/
def sphereReal (k : ℕ) (w : ℝ) : ℝ := (sphereEntire k w).re

variable {k : ℕ}

theorem sphereReal_eq (j : Fin k) {w : ℝ} (hw : 0 ≤ w) :
    sphereReal k w = sphereF j w := by
  rw [sphereReal, sphereEntire_real j hw, Complex.ofReal_re]

theorem sphereReal_derivative (j : Fin k) (w : ℝ) :
    HasDerivAt (sphereReal k) (sphereReal (k + 2) w / (2 * k)) w := by
  have h := (sphereEntire_hasDerivAt j (w : ℂ)).real_of_complex
  rw [show (2 : ℂ) * k = (((2 : ℝ) * k : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re] at h
  exact h

private theorem sphereReal_second_continuous (k : ℕ) :
    Continuous (fun w => sphereReal (k + 2 + 2) w / (2 * (↑(k + 2) : ℝ)) / (2 * k)) := by
  have hc : Continuous (sphereReal (k + 2 + 2)) := continuous_iff_continuousAt.mpr
    fun w => (sphereReal_derivative ⟨0, by omega⟩ w).continuousAt
  fun_prop

private theorem kernel_arg_nonneg (a b : ℝ) {x z q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hz : z ^ 2 ≤ x * q) : 0 ≤ a ^ 2 * x + b ^ 2 * q + 2 * a * b * z := by
  have hd : 0 ≤ a ^ 2 * x + b ^ 2 * q := by positivity
  have hs : (2 * a * b * z) ^ 2 ≤ (a ^ 2 * x + b ^ 2 * q) ^ 2 := by
    nlinarith only [sq_nonneg (a ^ 2 * x - b ^ 2 * q),
      mul_nonneg (sq_nonneg (2 * a * b)) (sub_nonneg.mpr hz)]
  have hb := (sq_le_sq.mp hs).trans_eq (abs_of_nonneg hd)
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp hb).1

/-- On a Gram matrix the smooth extension gives the original kernel. -/
theorem kernel_sphereReal_eq (j : Fin k) (a b : ℝ) {x z q : ℝ}
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hz : z ^ 2 ≤ x * q) :
    kernel (sphereReal k) a b x z q = kernel (sphereF j) a b x z q := by
  have hm : 0 ≤ a ^ 2 * x + b ^ 2 * q - 2 * a * b * z := by
    linarith only [kernel_arg_nonneg (-a) b hx hq hz]
  rw [kernel, kernel, sphereReal_eq j (kernel_arg_nonneg a b hx hq hz), sphereReal_eq j hm]

/-- `eq:taylor-real` for the spherical likelihood on every Gram matrix,
including singular ones. -/
theorem kernel_sphereF_taylor_real (j : Fin k) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    {x z q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hz : z ^ 2 ≤ x * q) :
    (kernel (sphereF j) a b x z q - sphereF j (b ^ 2 * q)) / a ^ 2 =
      boundaryTaylor (fun w => sphereReal (k + 2) w / (2 * k))
        (fun w => sphereReal (k + 2 + 2) w / (2 * (↑(k + 2) : ℝ)) / (2 * k))
        a b x z q := by
  rw [← kernel_sphereReal_eq j a b hx hq hz,
    ← sphereReal_eq j (mul_nonneg (sq_nonneg b) hq)]
  exact kernel_taylor_real (sphereReal_derivative j)
    (fun y => (sphereReal_derivative (k := k + 2) ⟨0, by omega⟩ y).div_const (2 * k))
    (sphereReal_second_continuous k) ha b x z q

/-- The axis limit for the spherical likelihood, locally uniform even
on real arguments outside the Gram cone using the entire extension. -/
theorem kernel_sphereReal_axis (j : Fin k) :
    TendstoLocallyUniformly
      (fun a (p : ℝ × ℝ × ℝ × ℝ) =>
        (kernel (sphereReal k) a p.1 p.2.1 p.2.2.1 p.2.2.2 -
          sphereReal k (p.1 ^ 2 * p.2.2.2)) / a ^ 2)
      (fun p => p.2.1 * (sphereReal (k + 2) (p.1 ^ 2 * p.2.2.2) / (2 * k)) +
        2 * p.1 ^ 2 * p.2.2.1 ^ 2 *
          (sphereReal (k + 2 + 2) (p.1 ^ 2 * p.2.2.2) / (2 * (↑(k + 2) : ℝ)) / (2 * k)))
      (𝓝[≠] (0 : ℝ)) :=
  kernel_taylor_axis (sphereReal_derivative j)
    (fun y => (sphereReal_derivative (k := k + 2) ⟨0, by omega⟩ y).div_const (2 * k))
    (sphereReal_second_continuous k)

end CLRT
