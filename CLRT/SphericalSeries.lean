module

public import CLRT.Sphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology
namespace CLRT

variable {k : ℕ}

private lemma bounded_coord (j : Fin k) :
    ∀ᵐ u ∂directions k, |u j| ≤ 1 := by
  filter_upwards [directions_unit j] with u hu
  have he : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
  nlinarith [sq_abs (u j)]

private lemma power_integrable (i j : Fin k) (n l : ℕ) (t : ℝ) :
    Integrable (fun u => (u j + t * u i) ^ n * u i ^ l) (directions k) := by
  refine Integrable.of_bound (by fun_prop) ((1 + |t|) ^ n) ?_
  filter_upwards [bounded_coord i, bounded_coord j] with u hi hj
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hi)).trans ?_
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add hj ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) hi)))

private lemma power_deriv (i j : Fin k) (n l : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ u, (u j + x * u i) ^ (n + 1) * u i ^ l ∂directions k)
      (((n : ℝ) + 1) * ∫ u, (u j + t * u i) ^ n * u i ^ (l + 1) ∂directions k) t := by
  let F (x : ℝ) (u : Fin k → ℝ) := (u j + x * u i) ^ (n + 1) * u i ^ l
  let G (x : ℝ) (u : Fin k → ℝ) := ((n : ℝ) + 1) * ((u j + x * u i) ^ n * u i ^ (l + 1))
  have hdiff (u : Fin k → ℝ) (x : ℝ) : HasDerivAt (fun r => F r u) (G x u) x := by
    have h := ((((hasDerivAt_id' x).mul_const (u i)).const_add (u j)).fun_pow (n + 1)).mul_const
      (u i ^ l)
    unfold F G
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun _ => by unfold F; fun_prop)
    (power_integrable i j (n + 1) l t) (by unfold G; fun_prop) ?_
    (integrable_const (((n : ℝ) + 1) * (2 + |t|) ^ n))
    (Filter.Eventually.of_forall fun u x _ => hdiff u x)).2
  filter_upwards [bounded_coord i, bounded_coord j] with u hi hj
  intro x hx
  have hx' : |x| ≤ 1 + |t| := by
    rw [mem_ball, Real.dist_eq] at hx
    exact (by linarith [abs_sub_abs_le_abs_sub x t])
  simp only [G, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hi)).trans ?_
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg x) hi]

/-- Even coordinate moments of the uniform direction in `sec:Fproperties`. -/
def sphereMoment (j : Fin k) (n : ℕ) : ℝ := ∫ u, u j ^ (2 * n) ∂directions k

private lemma moment_radial (j : Fin k) (v : Fin k → ℝ) (n : ℕ) :
    (∫ u, colDot u v ^ (2 * n) ∂directions k) = colSq v ^ n * sphereMoment j n := by
  obtain ⟨H, hH⟩ := rotate_exists (aligned j (colSq v)) v (aligned_sq j v)
  have hm : Measurable (fun u => colDot u v ^ (2 * n)) := by unfold colDot; fun_prop
  have he := integral_map_of_stronglyMeasurable (μ := directions k)
    (rotate_measurable H) hm.stronglyMeasurable
  rw [directions_rotate] at he
  unfold sphereMoment
  rw [← integral_const_mul]
  refine he.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  have h : colDot (rotate H u) v = colDot u (aligned j (colSq v)) := by
    rw [← rotate_dot H u (aligned j (colSq v)), hH]
  have hn : 0 ≤ colSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : colDot u (aligned j (colSq v)) = Real.sqrt (colSq v) * u j := by
    simp [colDot, aligned, mul_ite, mul_comm]
  simp only [h, hd, mul_pow, pow_mul, Real.sq_sqrt hn]

private lemma two_coordinates (i j : Fin k) (hij : i ≠ j) (t : ℝ) (n : ℕ) :
    (∫ u, (u j + t * u i) ^ (2 * n) ∂directions k) =
      (1 + t ^ 2) ^ n * sphereMoment j n := by
  let v (l : Fin k) := (if l = j then (1 : ℝ) else 0) + if l = i then t else 0
  have hd (u : Fin k → ℝ) : colDot u v = u j + t * u i := by
    simp [v, colDot, mul_add, Finset.sum_add_distrib, mul_ite, mul_comm]
  have hsq (l : Fin k) : v l ^ 2 =
      (if l = j then (1 : ℝ) else 0) + if l = i then t ^ 2 else 0 := by
    by_cases hj : l = j
    · subst l
      simp [v, Ne.symm hij]
    · by_cases hi : l = i <;> simp [v, hi, hj, hij]
  have hv : colSq v = 1 + t ^ 2 := by simp [colSq, hsq, Finset.sum_add_distrib]
  simpa only [hd, hv] using moment_radial j v n

private lemma mixed_first (i j : Fin k) (hij : i ≠ j) (n : ℕ) (t : ℝ) :
    (∫ u, (u j + t * u i) ^ (2 * n + 1) * u i ∂directions k) =
      t * (1 + t ^ 2) ^ n * sphereMoment j (n + 1) := by
  have hd := power_deriv i j (2 * n + 1) 0 t
  simp only [pow_zero, mul_one, zero_add, pow_one] at hd
  have he (x : ℝ) : (∫ u, (u j + x * u i) ^ (2 * n + 1 + 1) ∂directions k) =
      (1 + x ^ 2) ^ (n + 1) * sphereMoment j (n + 1) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    exact two_coordinates i j hij x _
  simp_rw [he] at hd
  have hd' := ((((hasDerivAt_id' t).fun_pow 2).const_add 1).fun_pow (n + 1)).mul_const
    (sphereMoment j (n + 1))
  have heq := hd.unique hd'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.add_sub_cancel, Nat.reduceSub, pow_one] at heq
  apply mul_left_cancel₀ (show 2 * (n : ℝ) + 1 + 1 ≠ 0 by positivity)
  exact heq.trans (by ring)

private lemma mixed_second (i j : Fin k) (hij : i ≠ j) (n : ℕ) :
    (2 * (n : ℝ) + 1) * (∫ u, u j ^ (2 * n) * u i ^ 2 ∂directions k) =
      sphereMoment j (n + 1) := by
  have hd := power_deriv i j (2 * n) 1 0
  simp only [pow_one, mixed_first i j hij n, zero_mul, add_zero, Nat.cast_mul,
    Nat.cast_ofNat] at hd
  have hd' := ((hasDerivAt_id' (0 : ℝ)).fun_mul
    ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add 1).fun_pow n)).mul_const
    (sphereMoment j (n + 1))
  simpa using hd.unique hd'

/-- `sec:Fproperties`. Rotation invariance gives the moment recursion
without requiring a separate beta-distribution reduction. -/
theorem sphere_moment_step (j : Fin k) (n : ℕ) :
    ((k : ℝ) + 2 * n) * sphereMoment j (n + 1) = (2 * (n : ℝ) + 1) * sphereMoment j n := by
  let m (i : Fin k) := ∫ u, u j ^ (2 * n) * u i ^ 2 ∂directions k
  have hint (i : Fin k) : Integrable (fun u => u j ^ (2 * n) * u i ^ 2) (directions k) := by
    simpa only [zero_mul, add_zero] using power_integrable i j (2 * n) 2 0
  have hsum : ∑ i, m i = sphereMoment j n := by
    unfold m sphereMoment
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    apply integral_congr_ae
    filter_upwards [directions_unit j] with u hu
    rw [← Finset.mul_sum, show (∑ i, u i ^ 2) = 1 from hu, mul_one]
  have he (i : Fin k) : (2 * (n : ℝ) + 1) * m i =
      sphereMoment j (n + 1) + if i = j then 2 * n * sphereMoment j (n + 1) else 0 := by
    by_cases h : i = j
    · subst i
      have hself : m j = sphereMoment j (n + 1) := by
        simp only [m, sphereMoment, ← pow_add, Nat.mul_succ]
      simp only [hself, ↓reduceIte]
      ring
    · simp only [h, ite_false, add_zero]
      exact mixed_second i j h n
  rw [← hsum, Finset.mul_sum]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Rising factorial in `eq:Fseries`. -/
def rising (r : ℝ) (n : ℕ) := ∏ l ∈ Finset.range n, (r + l)

private lemma rising_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < rising r n :=
  Finset.prod_pos fun _ _ => add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg _)

private lemma dim_pos (j : Fin k) : (0 : ℝ) < k :=
  Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)

/-- Even moments in `sec:Fproperties`. -/
theorem sphere_even_moment (j : Fin k) (n : ℕ) :
    sphereMoment j n = rising (1 / 2) n / rising (k / 2 : ℝ) n := by
  have hk := dim_pos j
  induction n with
  | zero => simp [sphereMoment, rising]
  | succ n ih =>
    have hd := rising_pos (show (0 : ℝ) < k / 2 by positivity) n
    have hs := sphere_moment_step j n
    rw [ih] at hs
    apply mul_left_cancel₀ (show (k : ℝ) + 2 * n ≠ 0 by positivity)
    refine hs.trans ?_
    simp only [rising, Finset.prod_range_succ] at hd ⊢
    field_simp
    ring

private lemma factorial_half (n : ℕ) :
    ((2 * n).factorial : ℝ) = 4 ^ n * n.factorial * rising (1 / 2) n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ (2 * n),
      Nat.factorial_succ n, pow_succ]
    push_cast
    rw [ih]
    simp only [rising, Finset.prod_range_succ]
    ring

/-- Explicit series coefficient in `eq:Fseries`. -/
def sphereCoeff (k n : ℕ) : ℝ := 1 / (4 ^ n * n.factorial * rising (k / 2) n)

private lemma moment_coefficient (j : Fin k) (n : ℕ) :
    sphereMoment j n / (2 * n).factorial = sphereCoeff k n := by
  rw [sphere_even_moment j, factorial_half, sphereCoeff]
  have hp := rising_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have hq := rising_pos (show (0 : ℝ) < k / 2 from half_pos (dim_pos j)) n
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp

private lemma neg_average (f : (Fin k → ℝ) → ℝ) (hm : Measurable f) :
    (∫ u, f u ∂directions k) = ∫ u, f (-u) ∂directions k := by
  have hneg : (directions k).map (fun x => -x) = directions k :=
    directions_rotate (LinearIsometryEquiv.neg ℝ (E := Vec k))
  have he := integral_map_of_stronglyMeasurable (μ := directions k)
    measurable_neg hm.stronglyMeasurable
  rwa [hneg] at he

/-- Odd moments in `sec:Fproperties`. -/
theorem sphere_odd_moment (j : Fin k) (n : ℕ) :
    (∫ u, u j ^ (2 * n + 1) ∂directions k) = 0 := by
  have h := neg_average (fun u : Fin k → ℝ => u j ^ (2 * n + 1)) (by fun_prop)
  simp only [Pi.neg_apply, pow_succ, even_two_mul n |>.neg_pow, mul_neg, integral_neg] at h
  rw [show (fun u : Fin k → ℝ => u j ^ (2 * n + 1)) =
    (fun u => u j ^ (2 * n) * u j) from funext fun _ => pow_succ _ _]
  linarith

private lemma average_cosh (j : Fin k) (w : ℝ) :
    sphereF j w = ∫ u, Real.cosh (Real.sqrt w * u j) ∂directions k := by
  have hi (r : ℝ) : Integrable (fun u => Real.exp (r * u j)) (directions k) := by
    refine Integrable.of_bound (show Measurable (fun u : Fin k → ℝ => Real.exp (r * u j))
      by fun_prop).aestronglyMeasurable (Real.exp |r|) ?_
    filter_upwards [bounded_coord j] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_of_le_one_right (abs_nonneg _) hu))
  have h := neg_average (fun u : Fin k → ℝ => Real.exp (Real.sqrt w * u j)) (by fun_prop)
  simp only [Pi.neg_apply, mul_neg, ← neg_mul] at h
  simp only [sphereF, Real.cosh_eq, ← neg_mul, integral_div, integral_add (hi _) (hi _)]
  linarith only [h]

/-- `eq:Fseries`. The defining integral agrees on its real nonnegative
domain with the power series of the direction-averaged likelihood. -/
theorem sphereF_hasSum (j : Fin k) {w : ℝ} (hw : 0 ≤ w) :
    HasSum (fun n : ℕ => sphereCoeff k n * w ^ n) (sphereF j w) := by
  let f (n : ℕ) (u : Fin k → ℝ) := (Real.sqrt w * u j) ^ (2 * n) / (2 * n).factorial
  let b (n : ℕ) := (Real.sqrt w) ^ (2 * n) / (2 * n).factorial
  have hb (n : ℕ) : ∀ᵐ u ∂directions k, ‖f n u‖ ≤ b n := by
    filter_upwards [bounded_coord j] with u hu
    unfold f b
    rw [norm_div, norm_pow, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu) _) (Nat.cast_nonneg _)
  have hi (n : ℕ) : Integrable (f n) (directions k) :=
    Integrable.of_bound (show Measurable (f n) by unfold f; fun_prop).aestronglyMeasurable
      (b n) (hb n)
  have hs : Summable (fun n => ∫ u, ‖f n u‖ ∂directions k) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      ?_ (Real.hasSum_cosh (Real.sqrt w)).summable
    intro n
    simpa using integral_mono_ae (hi n).norm (integrable_const (b n)) (hb n)
  have he (n : ℕ) : (∫ u, f n u ∂directions k) = sphereCoeff k n * w ^ n := by
    simp only [f, mul_pow, integral_div, integral_const_mul, ← moment_coefficient j, sphereMoment]
    rw [pow_mul, Real.sq_sqrt hw]
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [he] at h
  rw [average_cosh]
  simp_rw [Real.cosh_eq_tsum]
  exact h

/-- `eq:Fseries` with the rising factorial displayed explicitly. -/
theorem sphereF_series (j : Fin k) {w : ℝ} (hw : 0 ≤ w) :
    sphereF j w = ∑' n : ℕ, w ^ n / (4 ^ n * n.factorial * rising (k / 2) n) := by
  rw [← (sphereF_hasSum j hw).tsum_eq]
  exact tsum_congr fun n => by unfold sphereCoeff; ring

private lemma coeff_pos (j : Fin k) (n : ℕ) : 0 < sphereCoeff k n := by
  have hq := rising_pos (show (0 : ℝ) < k / 2 from half_pos (dim_pos j)) n
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold sphereCoeff
  positivity

private lemma coeff_deriv (j : Fin k) (n : ℕ) :
    sphereCoeff k (n + 1) * ((n : ℝ) + 1) = sphereCoeff (k + 2) n / (2 * k) := by
  have hr : rising ((k : ℝ) / 2) (n + 1) = rising (((k + 2 : ℕ) : ℝ) / 2) n * (k / 2) := by
    unfold rising
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Nat.cast_ofNat]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hk := dim_pos j
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hp := rising_pos (show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / 2 by positivity) n
  unfold sphereCoeff
  rw [hr, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

/-- Entire extension of the likelihood in `eq:Fseries`. -/
def sphereEntire (k : ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, (sphereCoeff k n : ℂ) * z ^ n

private lemma complex_summable (j : Fin k) (z : ℂ) :
    Summable fun n : ℕ => (sphereCoeff k n : ℂ) * z ^ n := by
  apply Summable.of_norm
  simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (coeff_pos j _).le]
  exact (sphereF_hasSum j (norm_nonneg z)).summable

/-- The extension in `eq:Fseries` agrees with the original expectation
on the nonnegative real axis. -/
theorem sphereEntire_real (j : Fin k) {w : ℝ} (hw : 0 ≤ w) :
    sphereEntire k w = (sphereF j w : ℂ) := by
  rw [sphereEntire, ← (sphereF_hasSum j hw).tsum_eq, Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [Complex.ofReal_mul, Complex.ofReal_pow]

private lemma series_deriv (j : Fin k) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun y : ℂ => (sphereCoeff k (n + 1) : ℂ) * y ^ (n + 1))
      ((sphereCoeff (k + 2) n : ℂ) * z ^ n / ((2 : ℂ) * k)) z := by
  have h := ((hasDerivAt_id' z).fun_pow (n + 1)).const_mul (sphereCoeff k (n + 1) : ℂ)
  have he := congrArg Complex.ofReal (coeff_deriv j n)
  push_cast at he
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  rw [← mul_assoc, he]
  ring

/-- The derivative recurrence `eq:Fderivative` for the entire extension. -/
theorem sphereEntire_hasDerivAt (j : Fin k) (z : ℂ) :
    HasDerivAt (sphereEntire k) (sphereEntire (k + 2) z / ((2 : ℂ) * k)) z := by
  let i : Fin (k + 2) := ⟨0, by omega⟩
  let R := ‖z‖ + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have hz : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; unfold R; linarith
  let g (n : ℕ) (y : ℂ) := (sphereCoeff k (n + 1) : ℂ) * y ^ (n + 1)
  let d (n : ℕ) (y : ℂ) := (sphereCoeff (k + 2) n : ℂ) * y ^ n / ((2 : ℂ) * k)
  have hb (n : ℕ) (y : ℂ) (hy : y ∈ ball (0 : ℂ) R) :
      ‖d n y‖ ≤ sphereCoeff (k + 2) n * R ^ n / ((2 : ℝ) * k) := by
    rw [mem_ball, dist_zero_right] at hy
    unfold d
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (coeff_pos i n).le, Complex.norm_ofNat, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hy.le _) (coeff_pos i n).le) (by positivity)
  have hs : Summable (fun n => g n z) :=
    (summable_nat_add_iff 1).mpr (complex_summable j z)
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((sphereF_hasSum i hR).summable.div_const ((2 : ℝ) * k))
    isOpen_ball (convex_ball _ _).isPreconnected (fun n y _ => series_deriv j n y) hb hz hs hz
  have he : sphereEntire k = fun y : ℂ => (sphereCoeff k 0 : ℂ) + ∑' n, g n y := by
    funext y
    rw [sphereEntire, (complex_summable j y).tsum_eq_zero_add, pow_zero, mul_one]
  rw [he]
  have hd : (∑' n, d n z) = sphereEntire (k + 2) z / ((2 : ℂ) * k) := by
    unfold d sphereEntire
    rw [tsum_div_const]
  rw [← hd]
  exact h.const_add _

/-- The derivative identity of `eq:Fderivative` on the closed half-line,
including the right derivative at zero. Lean's real square root is zero
for negative arguments, so the two-sided derivative at zero belongs to
the extension. -/
theorem sphereF_hasDerivWithinAt (j : Fin k) (i : Fin (k + 2)) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivWithinAt (sphereF j) (sphereF i w / (2 * k)) (Ici 0) w := by
  have h := (sphereEntire_hasDerivAt j (w : ℂ)).real_of_complex
  have hd : (sphereEntire (k + 2) w / ((2 : ℂ) * k)).re = sphereF i w / (2 * k) := by
    rw [sphereEntire_real i hw, show (2 : ℂ) * k = (((2 : ℝ) * k : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hd] at h
  have he (x : ℝ) (hx : 0 ≤ x) : sphereF j x = (sphereEntire k x).re := by
    rw [sphereEntire_real j hx, Complex.ofReal_re]
  exact h.hasDerivWithinAt.congr (fun x hx => he x hx) (he w hw)

/-- The ordinary derivative of the spherical expectation at a positive
argument, `eq:Fderivative`. -/
theorem sphereF_hasDerivAt (j : Fin k) (i : Fin (k + 2)) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (sphereF j) (sphereF i w / (2 * k)) w :=
  (sphereF_hasDerivWithinAt j i hw.le).hasDerivAt (Ici_mem_nhds hw)

/-- Positivity of F and its derivative on positive arguments
in the rearrangement argument of `sec:dual`. -/
theorem sphereF_pos (j : Fin k) {w : ℝ} (hw : 0 ≤ w) : 0 < sphereF j w := by
  have h0 : sphereF j 0 = 1 := by simp [sphereF]
  exact zero_lt_one.trans_le (h0.symm.le.trans (sphereF_monotone j hw))

/-- Strictly positive derivative from `eq:Fderivative` for positive arguments. -/
theorem sphereF_deriv_pos (j : Fin k) {w : ℝ} (hw : 0 < w) :
    0 < deriv (sphereF j) w := by
  let i : Fin (k + 2) := ⟨0, by omega⟩
  rw [(sphereF_hasDerivAt j i hw).deriv]
  exact div_pos (sphereF_pos i hw.le) (mul_pos two_pos (dim_pos j))

end CLRT
