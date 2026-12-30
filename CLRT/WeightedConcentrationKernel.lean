module

public import CLRT.WeightedConcentration
public import CLRT.SphereLimit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale

variable {k : ℕ}

/-- The entire spherical transform on the continuation region in
`eq:kernel-taylor` is controlled by exp(√|Y|). -/
theorem entire_upper (i : Fin k) {M : ℝ} (hM : 0 ≤ M)
    {Y : ℂ} (hY : ‖Y‖ ≤ M^2) : ‖sphereEntire k Y‖ ≤ Real.exp M := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq Y zero_lt_two
  rw [norm_pow] at hY
  have hz := (sq_le_sq₀ (norm_nonneg z) hM).mp hY
  rw [SphereLimit.complexIntegral i]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp M) ?_).trans_eq (by simp)
  filter_upwards [directions_unit i] with u hu
  have he : (u i) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hu
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.exp_le_exp]
  exact (mul_le_of_le_one_right (norm_nonneg z) (by nlinarith [sq_abs (u i)])).trans hz

theorem div_outer (i : Fin k) (z : ℂ) :
    ‖z / ((2:ℂ) * k)‖ ≤ ‖z‖ := by
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact div_le_self (norm_nonneg _) (by linarith)

private theorem entire_lipschitz (i : Fin k) {M : ℝ} (hM : 0 ≤ M)
    {Y Z : ℂ} (hY : ‖Y‖ ≤ M^2) (hZ : ‖Z‖ ≤ M^2) :
    ‖sphereEntire k Z - sphereEntire k Y‖ ≤ Real.exp M * ‖Z-Y‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (sphereEntire_hasDerivAt i z).differentiableAt) _
    (convex_closedBall (0:ℂ) (M^2))
    (by simpa [mem_closedBall] using hY) (by simpa [mem_closedBall] using hZ)
  intro z hz
  rw [(sphereEntire_hasDerivAt i z).deriv]
  exact (div_outer i _).trans (entire_upper (0 : Fin (k+2)) hM
    (by simpa [mem_closedBall] using hz))

/-- `eq:kernel-taylor`. A quadratic remainder bound from two applications
of the mean value theorem on an intersection of closed disks. -/
theorem entire_remainder (i : Fin k) {M : ℝ} (hM : 0 ≤ M)
    {Y d : ℂ} (hY : ‖Y‖ ≤ M^2) (hZ : ‖Y + d‖ ≤ M^2) :
    ‖sphereEntire k (Y+d) - sphereEntire k Y -
      sphereEntire (k+2) Y / ((2:ℂ)*k) * d‖ ≤ Real.exp M * ‖d‖^2 := by
  let D := sphereEntire (k+2) Y / ((2:ℂ)*k)
  let g (z : ℂ) := sphereEntire k z - D * (z-Y)
  have hg (z : ℂ) :
      HasDerivAt g (sphereEntire (k+2) z / ((2:ℂ)*k) - D) z := by
    simpa only [mul_one] using! (sphereEntire_hasDerivAt i z).sub
      (((hasDerivAt_id' z).sub_const Y).const_mul D)
  let S := closedBall (0:ℂ) (M^2) ∩ closedBall Y ‖d‖
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hb (z : ℂ) (hz : z ∈ S) : ‖deriv g z‖ ≤ Real.exp M * ‖d‖ := by
    have hp : ‖z‖ ≤ M^2 := by simpa [mem_closedBall] using hz.1
    have hd : ‖z-Y‖ ≤ ‖d‖ := by simpa [mem_closedBall, dist_eq_norm] using hz.2
    rw [(hg z).deriv]
    unfold D
    rw [← sub_div]
    exact (div_outer i _).trans ((entire_lipschitz (0 : Fin (k+2)) hM hY hp).trans
      (mul_le_mul_of_nonneg_left hd (Real.exp_pos M).le))
  have h₁ : Y ∈ S := by simp [S,mem_closedBall,hY]
  have h₂ : Y+d ∈ S := by simp [S,mem_closedBall,hZ,dist_eq_norm]
  have h := hs.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hg z).differentiableAt) hb h₁ h₂
  simpa [g, D, sub_right_comm, sq, mul_assoc] using h

/-- `eq:compare`. The argument of the second boundary value. -/
def Yzero (A : ℝ) (w c : ℂ) (x : Alt) : ℂ :=
  (1-w) * (A:ℂ)^2 * (radius x : ℂ)^2 - c * (x.b : ℂ)^2

/-- In `eq:kernel-taylor` the increment is a times this expression.
The two signs correspond to the two values r and -r of √(wc). -/
def step (A : ℝ) (w r : ℂ) (x : Alt) : ℂ :=
  (x.a : ℂ) * (A:ℂ)^2 * w + 2 * Complex.I * (x.b : ℂ) * A * r

/-- The complex integrand against dμ/N in `eq:compare` with r = √(wc).
Allowing any r avoids committing to a branch in the estimates. -/
def comparison (k : ℕ) (A : ℝ) (w c r : ℂ) (x : Alt) : ℂ :=
  let y := Yzero A w c x
  ((sphereEntire k (y + x.a * step A w r x) +
    sphereEntire k (y + x.a * step A w (-r) x))/2 - sphereEntire k y) / (x.a:ℂ)^2

def residual (k : ℕ) (Y : ℂ) (a : ℝ) (d : ℂ) : ℂ :=
  (sphereEntire k (Y+a*d) - sphereEntire k Y -
    sphereEntire (k+2) Y / ((2:ℂ)*k) * (a*d)) / (a:ℂ)^2

theorem residual_norm (i : Fin k) {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    {Y d : ℂ} (hY : ‖Y‖ ≤ M^2) (hd : ‖Y + a*d‖ ≤ M^2) :
    ‖residual k Y a d‖ ≤ Real.exp M * ‖d‖^2 := by
  have h := entire_remainder i hM hY hd
  rw [residual, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
      div_le_iff₀ (sq_pos_of_pos ha)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at h
  exact h.trans_eq (by ring)

private theorem decompose (k : ℕ) (A : ℝ) (w c r : ℂ) (x : Alt) :
    let y := Yzero A w c x
    comparison k A w c r x =
      sphereEntire (k+2) y / ((2:ℂ)*k) * ((A:ℂ)^2 * w) +
      (residual k y x.a (step A w r x) + residual k y x.a (step A w (-r) x)) / 2 := by
  intro y
  have ha : (x.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr x.ha.ne'
  unfold comparison residual step y
  dsimp only
  field_simp
  ring

/-- `eq:kernel-taylor`. Cancellation of the opposite cross terms yields
an estimate uniform even when the first mean approaches zero. -/
theorem comparison_bound (i : Fin k) {A M D : ℝ} {w c r : ℂ} {x : Alt} (hM : 0 ≤ M)
    (hy : ‖Yzero A w c x‖ ≤ M^2)
    (hp : ‖Yzero A w c x + x.a * step A w r x‖ ≤ M^2)
    (hm : ‖Yzero A w c x + x.a * step A w (-r) x‖ ≤ M^2)
    (hdp : ‖step A w r x‖ ≤ D) (hdm : ‖step A w (-r) x‖ ≤ D) :
    ‖comparison k A w c r x‖ ≤ (A^2 * ‖w‖ + D^2) * Real.exp M := by
  have hp' := (residual_norm i hM x.ha hy hp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdp 2) (Real.exp_pos _).le)
  have hm' := (residual_norm i hM x.ha hy hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdm 2) (Real.exp_pos _).le)
  have hf := (div_outer i _).trans (entire_upper (0 : Fin (k+2)) hM hy)
  rw [decompose]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul ((A:ℂ)^2), norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_div _ (2:ℂ), Complex.norm_ofNat]
  have he := (norm_add_le _ _).trans (add_le_add hp' hm')
  linarith only [he, mul_le_mul_of_nonneg_right hf (show 0 ≤ A^2*‖w‖ by positivity)]

private theorem radius_sq (x : Alt) : radius x^2 = x.a^2 + x.b^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Substitution into the two endpoint arguments in `eq:compare`. -/
theorem argument_eq (A : ℝ) (w c r : ℂ) (x : Alt) :
    Yzero A w c x + x.a * step A w r x =
      (A:ℂ)^2 * (x.a:ℂ)^2 + (1-w) * (A:ℂ)^2 * (x.b:ℂ)^2 -
        c * (x.b:ℂ)^2 + 2 * Complex.I * x.a * x.b * A * r := by
  rw [Yzero, step, ← Complex.ofReal_pow (radius x), radius_sq]
  push_cast
  ring

private theorem zero_bound {A L ε : ℝ} {w c : ℂ} (x : Alt) (hA : 1 ≤ A)
    (hw : ‖1-w‖ ≤ 1+ε) (hc : ‖c‖ ≤ L) :
    ‖Yzero A w c x‖ ≤ (1+ε)*A^2*radius x^2 + 2*L*A*radius x^2 := by
  have hL := (norm_nonneg c).trans hc
  have h0 := zero_le_one.trans hA
  unfold Yzero
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (sq_nonneg _)) ?_
  exact mul_le_mul (hc.trans (by nlinarith : L ≤ 2*L*A))
    (by rw [radius_sq]; exact le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) (by positivity)

private theorem step_bound {A L ε : ℝ} {w c r : ℂ} (x : Alt) (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hw : ‖1-w‖ ≤ 1+ε) (hc : ‖c‖ ≤ L) (hr : ‖r‖ ≤ L) :
    ‖Yzero A w c x + x.a * step A w r x‖ ≤
      (1+ε)*A^2*radius x^2 + 2*L*A*radius x^2 := by
  have hL := (norm_nonneg c).trans hc
  have h0 := zero_le_one.trans hA
  rw [argument_eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _)).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg x.ha.le, abs_of_nonneg x.hb, abs_of_nonneg h0,
    Complex.norm_I, Complex.norm_ofNat, mul_one]
  rw [radius_sq]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (sq_nonneg A)) (sq_nonneg x.b)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg x.b)
  have h₃ := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 2*x.a*x.b*A from mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two x.ha.le) x.hb) h0)
  have h₄ := mul_le_mul_of_nonneg_left
    (show 2*x.a*x.b ≤ x.a^2+x.b^2 by nlinarith [sq_nonneg (x.a-x.b)])
    (mul_nonneg hL h0)
  have h₅ := mul_le_mul_of_nonneg_left hA (mul_nonneg hL (sq_nonneg x.b))
  linarith only [h₁,h₂,h₃,h₄,h₅, mul_nonneg (mul_nonneg hε (sq_nonneg A)) (sq_nonneg x.a),
    mul_nonneg (mul_nonneg hL h0) (sq_nonneg x.a)]

private theorem polynomial_step {A : ℝ} {w r : ℂ} (x : Alt) (hA : 1 ≤ A)
    (hw : ‖w‖ ≤ A) (hr : ‖r‖ ≤ A) :
    ‖step A w r x‖ ≤ 3*(1+A+radius x)^4 := by
  have h0 := zero_le_one.trans hA
  let P := 1+A+radius x
  have hR := radius_pos x
  have hP : A ≤ P := by unfold P; linarith
  have hv : radius x ≤ P := by unfold P; linarith
  have ha : x.a ≤ P := le_trans ((sq_le_sq₀ x.ha.le hR.le).mp
    (by rw [radius_sq]; exact le_add_of_nonneg_right (sq_nonneg _))) hv
  have hb : x.b ≤ P := le_trans ((sq_le_sq₀ x.hb hR.le).mp
    (by rw [radius_sq]; exact le_add_of_nonneg_left (sq_nonneg _))) hv
  have h₀ := h0.trans hP
  unfold step
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg x.ha.le, abs_of_nonneg x.hb, abs_of_nonneg h0,
    Complex.norm_I, Complex.norm_ofNat, mul_one]
  have h₁ : x.a * A^2 * ‖w‖ ≤ P * P^2 * P := by gcongr; order
  have h₂ : 2 * x.b * A * ‖r‖ ≤ 2 * P * P * P := by gcongr; order
  have h₃ := pow_le_pow_right₀ (hA.trans hP) (by decide : 3 ≤ 4)
  change _ ≤ 3 * P^4
  linarith

private theorem polynomial_bound {A R : ℝ} {w : ℂ}
    (hR : 0 < R) (hA : 10 ≤ A) (hw : ‖w‖ ≤ A) :
    A^2 * ‖w‖ + (3*(1+A+R)^4)^2 ≤ (1+A+R)^9 := by
  let P := 1+A+R
  have hp : 10 ≤ P := by unfold P; linarith
  have hh : A ≤ P := by unfold P; linarith
  have ha : 0 ≤ A := by linarith
  have h₁ : A^2 * ‖w‖ ≤ P^2 * P := by gcongr; order
  have h₂ := pow_le_pow_right₀ (show 1 ≤ P by linarith) (by decide : 3 ≤ 8)
  have h₃ := mul_le_mul_of_nonneg_left hp (show 0 ≤ P^8 by positivity)
  change _ + (3 * P^4)^2 ≤ P^9
  linarith only [h₁,h₂,h₃]

private theorem endpoint_bound {A L ε R : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hsize : 2*L/ε ≤ A) :
    (1+ε)*A^2*R^2 + 2*L*A*R^2 ≤ ((1+ε)*A*R)^2 := by
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hsize)
    (mul_nonneg (zero_le_one.trans hA) (sq_nonneg R))
  linarith only [h₁,sq_nonneg (ε*A*R)]

/-- The integrand of `eq:compare` obeys the Appendix B.3 envelope near
the entire real segment [0,1], uniformly in the sign of the square root. -/
theorem comparison_envelope (i : Fin k) {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ w c r : ℂ, ‖1-w‖ ≤ 1+ε → ‖w‖ ≤ L → ‖c‖ ≤ L → ‖r‖ ≤ L →
      ∀ x : Alt, ‖comparison k A w c r x‖ ≤ envelope 9 0 ε A (radius x) := by
  filter_upwards [eventually_ge_atTop (10:ℝ), eventually_ge_atTop L,
    eventually_ge_atTop (2*L/ε)] with A hA hL hsize
  intro w c r hw hw' hc hr x
  have hr' : ‖-r‖ ≤ L := by rwa [norm_neg]
  have hA' : 1 ≤ A := by linarith
  have hAp := zero_lt_one.trans_le hA'
  have hR := radius_pos x
  have h := endpoint_bound (R := radius x) hA' hε hsize
  have hy := (zero_bound x hA' hw hc).trans h
  have hp := (step_bound x hA' hε.le hw hc hr).trans h
  have hm := (step_bound x hA' hε.le hw hc hr').trans h
  have hd := polynomial_step x hA' (hw'.trans hL) (hr.trans hL)
  have hd' := polynomial_step x hA' (hw'.trans hL) (hr'.trans hL)
  apply (comparison_bound i (by positivity) hy hp hm hd hd').trans
  rw [envelope, zero_mul, zero_div, add_zero,
    show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (polynomial_bound hR hA (hw'.trans hL))
    (Real.exp_pos _).le

/-- The normalized complex kernel J of `eq:J`. -/
def J (i : Fin k) (A : ℝ) (w c r : ℂ) (x : Alt) : ℂ :=
  comparison k A w c r x / ((deriv (sphereF i) ((A * radius x)^2) : ℝ) : ℂ)

/-- The derivative weight exactly cancels the normalizing derivative in
the norm of J for each index, even when a is arbitrarily small. -/
theorem derivativeWeight_J (i : Fin k) {A : ℝ} (hA : 0 < A)
    (μ : FinitePrior Alt) (x : μ.indices) (w c r : ℂ) :
    derivativeWeight i A μ x * ‖J i A w c r x‖ =
      μ.weight x * ‖comparison k A w c r x‖ / N i A μ := by
  have hd := sphereF_deriv_pos i (sq_pos_of_pos (mul_pos hA (radius_pos x)))
  rw [derivativeWeight, J, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hN := N_pos i hA μ
  rw [mul_pow] at hd
  field_simp

/-- Appendix C.3, `eq:J`, for the actual continued weights. For every
fixed tolerance the total contribution of J in absolute value outside
the radial band is exponentially small. This includes real w down to
zero, and complex neighborhoods of any point of [0,1]. -/
theorem J_tail (i : Fin k) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ w c r : ℂ, ‖1-w‖ ≤ 1 + margin τ δ →
      ‖w‖ ≤ L → ‖c‖ ≤ L → ‖r‖ ≤ L → ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ S : Finset μ.indices, (∀ x ∈ S, δ ≤ |radius x / A - 1/τ|) →
      (∑ x ∈ S, derivativeWeight i A μ x * ‖J i A w c r x‖) ≤
        Real.exp (-(τ*δ^2/8) * A^2) := by
  filter_upwards [envelope_tail i hτ hδ (show (0:ℝ) ≤ 9 by norm_num) le_rfl,
    comparison_envelope i (margin_pos hτ hδ) L, eventually_gt_atTop (0:ℝ)] with A he hk hA
  intro w c r hw hw' hc hr μ hN S hS
  simp_rw [derivativeWeight_J i hA]
  rw [← Finset.sum_div]
  refine le_trans ?_ (he _ le_rfl μ hN S hS)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hk w c r hw hw' hc hr x) (μ.nonneg x)) (N_pos i hA μ).le

/-- The omitted contribution from the complement of the paper's interval
𝓘 in `eq:J`. The same bound works for all variables in the stated range. -/
theorem J_outside (i : Fin k) {τ : ℝ} (hτ : 0 < τ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ w c r : ℂ, ‖1-w‖ ≤ 1 + margin τ (1/(2*τ)) →
      ‖w‖ ≤ L → ‖c‖ ≤ L → ‖r‖ ≤ L → ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      (∑ x : μ.indices with radius x.val / A ∉ Icc (1/(2*τ)) (2/τ),
        derivativeWeight i A μ x * ‖J i A w c r x‖) ≤
        Real.exp (-(1/(32*τ)) * A^2) := by
  filter_upwards [J_tail i hτ (show 0 < 1/(2*τ) by positivity) L] with A h
  intro w c r hw hw' hc hr μ hN
  rw [show (1:ℝ)/(32*τ) = τ*(1/(2*τ))^2/8 by field_simp; norm_num]
  apply h w c r hw hw' hc hr μ hN
  intro x hx
  exact outside_band hτ (Finset.mem_filter.mp hx).2

end CLRT.Scale
