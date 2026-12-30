module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two-column least-squares problem

Section `sec:clrt` uses columns indexed by a finite set (in particular `Fin k`).
The two coordinates of a direction in the column space are written separately.
All eigenvalue statements below are over the reals.
-/

@[expose] public section

namespace CLRT

/-- Section `sec:clrt`. Eigenvalues of the symmetric matrix with rows (x,z), (z,q),
defined by the two coordinate equations for a unit eigenvector. -/
def gramEigenvalues (x q z : ℝ) : Set ℝ :=
  {r | ∃ v w : ℝ, v ^ 2 + w ^ 2 = 1 ∧ x*v + z*w = r*v ∧ z*v + q*w = r*w}

/-- Section `sec:clrt`. The upper root of the Gram characteristic polynomial. -/
noncomputable def gramPlus (x q z : ℝ) : ℝ :=
  (x + q + Real.sqrt ((x - q) ^ 2 + 4 * z ^ 2)) / 2

/-- Section `sec:main`. The lower Gram root, expressed using the trace. -/
noncomputable def gramMinus (x q z : ℝ) : ℝ := x + q - gramPlus x q z

/-- Section `sec:clrt`. Twice the gain in maximized log-likelihood. -/
noncomputable def lrStatistic (x q z : ℝ) : ℝ := gramPlus x q z - q

private theorem char_eq (x q z : ℝ) :
    (gramPlus x q z - x) * (gramPlus x q z - q) = z ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (x - q) ^ 2 + 4 * z ^ 2 by positivity)
  unfold gramPlus
  linarith only [hs]

private theorem diagonal_le (x q z : ℝ) : x ≤ gramPlus x q z ∧ q ≤ gramPlus x q z := by
  have h : (x - q) ^ 2 ≤ (x - q) ^ 2 + 4 * z ^ 2 := by
    exact le_add_of_nonneg_right (by positivity)
  unfold gramPlus
  constructor
  · linarith only [Real.le_sqrt_of_sq_le h]
  · linarith only [Real.neg_sqrt_le_of_sq_le h]

private theorem eigen_of_char_eq {x q z r : ℝ} (h : (r - x) * (r - q) = z ^ 2) :
    r ∈ gramEigenvalues x q z := by
  by_cases hr : r = q
  · subst r
    have hz : z = 0 := sq_eq_zero_iff.mp (by simpa using h.symm)
    exact ⟨0, 1, by norm_num, by simp [hz], by simp⟩
  let d := Real.sqrt ((r - q) ^ 2 + z ^ 2)
  have hd : 0 < d :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
      (sq_nonneg _))
  have hd2 : d ^ 2 = (r - q) ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨(r - q) / d, z / d, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hd2, div_self (hd2 ▸ (pow_ne_zero 2 hd.ne'))]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
    exact congrArg (fun s : ℝ => s / d) (by linarith only [h])
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
    ring

/-- Section `sec:clrt`. Upper bound for the quadratic form on the unit circle.
This also covers a repeated eigenvalue. -/
theorem gram_rayleigh_le (x q z v w : ℝ) (hu : v ^ 2 + w ^ 2 = 1) :
    v ^ 2 * x + 2*v*w*z + w ^ 2 * q ≤ gramPlus x q z := by
  let r := gramPlus x q z
  have hx : x ≤ r := (diagonal_le x q z).1
  have hq : q ≤ r := (diagonal_le x q z).2
  have hp : (r - x) * (r - q) = z ^ 2 := char_eq x q z
  change v ^ 2 * x + 2*v*w*z + w ^ 2 * q ≤ r
  rcases hq.eq_or_lt with h | h
  · have hz : z = 0 := sq_eq_zero_iff.mp (by simpa [h] using hp.symm)
    rw [hz, h]
    linarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hx),
      congrArg (fun t : ℝ => t * r) hu]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [sq_nonneg ((r - q) * w - z * v),
      congrArg (fun t : ℝ => t * v ^ 2) hp,
      congrArg (fun t : ℝ => t * (r - q) * r) hu]

private theorem rayleigh_of_eigen {x q z r v w : ℝ}
    (hu : v ^ 2 + w ^ 2 = 1) (h₁ : x*v + z*w = r*v) (h₂ : z*v + q*w = r*w) :
    v ^ 2*x + 2*v*w*z + w ^ 2*q = r := by
  linarith only [congrArg (fun t : ℝ => t * v) h₁, congrArg (fun t : ℝ => t * w) h₂,
    congrArg (fun t : ℝ => t * r) hu]

/-- Sections `sec:clrt` and `sec:main`. The upper and lower roots are the
largest and smallest eigenvalues of the two-column Gram matrix. -/
theorem gram_extreme_eigenvalues (x q z : ℝ) :
    IsGreatest (gramEigenvalues x q z) (gramPlus x q z) ∧
    IsLeast (gramEigenvalues x q z) (gramMinus x q z) := by
  constructor
  · refine ⟨eigen_of_char_eq (char_eq x q z), ?_⟩
    rintro r ⟨v, w, hu, h₁, h₂⟩
    rw [← rayleigh_of_eigen hu h₁ h₂]
    exact gram_rayleigh_le x q z v w hu
  · refine ⟨eigen_of_char_eq ?_, ?_⟩
    · unfold gramMinus
      linarith only [char_eq x q z]
    · rintro r ⟨v, w, hu, h₁, h₂⟩
      have hperp := gram_rayleigh_le x q z (-w) v (by linarith only [hu])
      unfold gramMinus
      linarith only [hperp, rayleigh_of_eigen hu h₁ h₂,
        congrArg (fun t : ℝ => t * (x + q)) hu]

/-- Section `sec:clrt`. The variational characterization used to optimize the fit. -/
theorem gram_rayleigh_max (x q z : ℝ) :
    IsGreatest {l | ∃ v w : ℝ, v ^ 2 + w ^ 2 = 1 ∧ v ^ 2*x + 2*v*w*z + w ^ 2*q = l}
      (gramPlus x q z) := by
  constructor
  · obtain ⟨v, w, hu, h₁, h₂⟩ := (gram_extreme_eigenvalues x q z).1.1
    exact ⟨v, w, hu, rayleigh_of_eigen hu h₁ h₂⟩
  · rintro _ ⟨v, w, hu, rfl⟩
    exact gram_rayleigh_le x q z v w hu

/-- Section `sec:clrt`, equation `eq:boundary`. The determinant condition for
acceptance, including the boundary case of equality. -/
theorem lr_le_iff_det (x q z c : ℝ) (hc : 0 < c) :
    lrStatistic x q z ≤ c ↔ z ^ 2 ≤ c * (q + c - x) := by
  unfold lrStatistic gramPlus
  constructor
  · intro h
    have hs : Real.sqrt ((x - q) ^ 2 + 4 * z ^ 2) ≤ q + 2*c - x := by linarith only [h]
    linarith only [(Real.sqrt_le_iff.mp hs).2]
  · intro h
    have hx : 0 ≤ q + c - x := nonneg_of_mul_nonneg_right ((sq_nonneg z).trans h) hc
    have hs : Real.sqrt ((x - q) ^ 2 + 4 * z ^ 2) ≤ q + 2*c - x :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hc, hx], by linarith only [h]⟩
    linarith only [hs]

/-- Section `sec:clrt`, equation `eq:boundary`. Acceptance is equivalent to
the first scalar inequality for all q, including q = 0. -/
theorem lr_le_iff (x q z c : ℝ) (hc : 0 < c) :
    lrStatistic x q z ≤ c ↔ x + z ^ 2 / c ≤ q + c := by
  rw [lr_le_iff_det x q z c hc, ← le_sub_iff_add_le', div_le_iff₀ hc, mul_comm c]

/-- Section `sec:main`, proof of `thm:main` for a single instrument. -/
theorem lr_one_instrument (s t : ℝ) : lrStatistic (s ^ 2) (t ^ 2) (s * t) = s ^ 2 := by
  have hd : (s ^ 2 - t ^ 2) ^ 2 + 4 * (s * t) ^ 2 = (s ^ 2 + t ^ 2) ^ 2 := by ring
  unfold lrStatistic gramPlus
  rw [hd, Real.sqrt_sq (by positivity : 0 ≤ s ^ 2 + t ^ 2)]
  ring

section Columns

variable {ι : Type*} [Fintype ι]

/-- Section `sec:clrt`. Squared Euclidean norm of a column. -/
noncomputable def colSq (S : ι → ℝ) : ℝ := ∑ i, S i ^ 2

/-- Section `sec:clrt`. The cross product z = S'T. -/
noncomputable def colDot (S T : ι → ℝ) : ℝ := ∑ i, S i * T i

/-- Section `sec:clrt`. The least-squares candidate for a fixed direction (v,w). -/
noncomputable def fitColumn (S T : ι → ℝ) (v w : ℝ) : ι → ℝ :=
  fun i => v * S i + w * T i

/-- Section `sec:clrt`. Sum of squared residuals for columns of means v m and w m. -/
noncomputable def rankOneRSS (S T m : ι → ℝ) (v w : ℝ) : ℝ :=
  ∑ i, ((S i - v * m i) ^ 2 + (T i - w * m i) ^ 2)

/-- Section `sec:clrt`. The squared length of the fitted column is the
quadratic form of the two-dimensional Gram matrix. -/
theorem fitColumn_sq (S T : ι → ℝ) (v w : ℝ) :
    colSq (fitColumn S T v w) =
      v ^ 2 * colSq S + 2*v*w*colDot S T + w ^ 2 * colSq T := by
  unfold colSq fitColumn colDot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Section `sec:clrt`. Completing squares gives the residual sum for an
arbitrary m as the fitted residual plus the squared distance to the fit. -/
theorem rankOneRSS_decomposition (S T m : ι → ℝ) (v w : ℝ) (hu : v ^ 2 + w ^ 2 = 1) :
    rankOneRSS S T m v w =
      colSq S + colSq T - colSq (fitColumn S T v w) + colSq (m - fitColumn S T v w) := by
  unfold rankOneRSS colSq fitColumn
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply]
  linarith only [congrArg (fun t : ℝ => t * m i ^ 2) hu]

private theorem colSq_nonneg (S : ι → ℝ) : 0 ≤ colSq S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Section `sec:clrt`. The zero norm case needed at q = 0. -/
theorem colSq_eq_zero (S : ι → ℝ) : colSq S = 0 ↔ S = 0 := by
  unfold colSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- Section `sec:clrt`. For each unit direction the candidate m = (S,T)(v,w)'
is the unique least-squares fit. -/
theorem fitColumn_unique (S T m : ι → ℝ) (v w : ℝ) (hu : v ^ 2 + w ^ 2 = 1) :
    rankOneRSS S T m v w ≤ rankOneRSS S T (fitColumn S T v w) v w ↔
      m = fitColumn S T v w := by
  rw [rankOneRSS_decomposition S T m v w hu, rankOneRSS_decomposition S T _ v w hu,
    sub_self, (colSq_eq_zero (0 : ι → ℝ)).mpr rfl, add_le_add_iff_left]
  exact ⟨fun h => sub_eq_zero.mp ((colSq_eq_zero _).mp (le_antisymm h (colSq_nonneg _))),
    fun h => by rw [h, sub_self, (colSq_eq_zero (0 : ι → ℝ)).mpr rfl]⟩

/-- Section `sec:clrt`. The fitted sum of squares is maximized over
all unit right factors at the larger Gram eigenvalue. -/
theorem fitted_sum_max (S T : ι → ℝ) :
    IsGreatest {l | ∃ v w : ℝ, v ^ 2 + w ^ 2 = 1 ∧ colSq (fitColumn S T v w) = l}
      (gramPlus (colSq S) (colSq T) (colDot S T)) := by
  simp only [fitColumn_sq]
  exact gram_rayleigh_max _ _ _

/-- Section `sec:main`. Over the rank-at-most-one means, the minimum
residual sum of squares is the smaller eigenvalue. -/
theorem rankOneRSS_min (S T : ι → ℝ) :
    IsLeast {l | ∃ (m : ι → ℝ) (v w : ℝ), v ^ 2 + w ^ 2 = 1 ∧ rankOneRSS S T m v w = l}
      (gramMinus (colSq S) (colSq T) (colDot S T)) := by
  constructor
  · obtain ⟨v, w, hu, hm⟩ := (fitted_sum_max S T).1
    refine ⟨fitColumn S T v w, v, w, hu, ?_⟩
    unfold gramMinus
    rw [rankOneRSS_decomposition S T _ v w hu, sub_self,
      (colSq_eq_zero (0 : ι → ℝ)).mpr rfl, add_zero, hm]
  · rintro _ ⟨m, v, w, hu, rfl⟩
    rw [rankOneRSS_decomposition S T _ v w hu]
    have hfit : colSq (fitColumn S T v w) ≤ gramPlus (colSq S) (colSq T) (colDot S T) :=
      (fitted_sum_max S T).2 ⟨v, w, hu, rfl⟩
    unfold gramMinus
    exact (sub_le_sub_left hfit _).trans (le_add_of_nonneg_right (colSq_nonneg _))

/-- Section `sec:clrt`. The null allows any second column and fits it exactly. -/
theorem nullRSS_min (S T : ι → ℝ) :
    IsLeast {l | ∃ m : ι → ℝ, rankOneRSS S T m 0 1 = l} (colSq S) := by
  constructor
  · exact ⟨T, by simp [rankOneRSS, colSq]⟩
  · rintro _ ⟨m, rfl⟩
    unfold colSq rankOneRSS
    apply Finset.sum_le_sum
    intro i _
    rw [zero_mul, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Section `sec:clrt`. In the standardized Gaussian experiment `eq:experiment`,
the common additive log-density constant is K. The statistic is twice the
difference between the rank-one and null maxima. -/
theorem gaussian_loglikelihood_gain (S T : ι → ℝ) (K : ℝ) :
    ∃ M M₀ : ℝ,
      IsGreatest {l | ∃ (m : ι → ℝ) (v w : ℝ), v ^ 2 + w ^ 2 = 1 ∧
        K - rankOneRSS S T m v w / 2 = l} M ∧
      IsGreatest {l | ∃ m : ι → ℝ, K - rankOneRSS S T m 0 1 / 2 = l} M₀ ∧
      2 * (M - M₀) = lrStatistic (colSq S) (colSq T) (colDot S T) := by
  refine ⟨K - gramMinus (colSq S) (colSq T) (colDot S T) / 2, K - colSq S / 2,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, v, w, hu, hm⟩ := (rankOneRSS_min S T).1
    exact ⟨m, v, w, hu, by rw [hm]⟩
  · rintro _ ⟨m, v, w, hu, rfl⟩
    have hl : gramMinus (colSq S) (colSq T) (colDot S T) ≤ rankOneRSS S T m v w :=
      (rankOneRSS_min S T).2 ⟨m, v, w, hu, rfl⟩
    linarith only [hl]
  · obtain ⟨m, hm⟩ := (nullRSS_min S T).1
    exact ⟨m, by rw [hm]⟩
  · rintro _ ⟨m, rfl⟩
    have hl : colSq S ≤ rankOneRSS S T m 0 1 := (nullRSS_min S T).2 ⟨m, rfl⟩
    linarith only [hl]
  · unfold gramMinus lrStatistic
    ring

/-- Section `sec:clrt`, following `eq:boundary`. At q = 0 the statistic equals x. -/
theorem lr_zero_q (S T : ι → ℝ) (hq : colSq T = 0) :
    lrStatistic (colSq S) (colSq T) (colDot S T) = colSq S := by
  have hz : colDot S T = 0 := by rw [(colSq_eq_zero T).mp hq]; simp [colDot]
  unfold lrStatistic gramPlus
  simp only [hq, hz, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      Real.sqrt_sq (colSq_nonneg S)]
  ring

omit [Fintype ι] in
/-- Section `sec:clrt`. Any two columns with a common direction y admit
a unit right factor, even when both mean coefficients vanish. -/
theorem normalize_rank_one (y : ι → ℝ) (a b : ℝ) :
    ∃ (m : ι → ℝ) (v w : ℝ), v ^ 2 + w ^ 2 = 1 ∧
      (∀ i, v * m i = a * y i) ∧ (∀ i, w * m i = b * y i) := by
  let d := Real.sqrt (a ^ 2 + b ^ 2)
  have hd : d ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h : d = 0
  · have ha : a = 0 := sq_eq_zero_iff.mp (by
      rw [h] at hd
      linarith only [hd, sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by
      rw [h] at hd
      linarith only [hd, sq_nonneg a, sq_nonneg b])
    exact ⟨0, 0, 1, by norm_num, by simp [ha], by simp [hb]⟩
  · refine ⟨fun i => d * y i, a / d, b / d, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hd, div_self (pow_ne_zero 2 h)]
    · intro i
      rw [← mul_assoc, div_mul_cancel₀ _ h]
    · intro i
      rw [← mul_assoc, div_mul_cancel₀ _ h]

/-- Section `sec:main`. The residual eigenvalue is nonnegative and the
likelihood ratio statistic lies between zero and x. -/
theorem lr_bounds (S T : ι → ℝ) :
    0 ≤ gramMinus (colSq S) (colSq T) (colDot S T) ∧
    0 ≤ lrStatistic (colSq S) (colSq T) (colDot S T) ∧
    lrStatistic (colSq S) (colSq T) (colDot S T) ≤ colSq S := by
  have h : 0 ≤ gramMinus (colSq S) (colSq T) (colDot S T) := by
    obtain ⟨m, v, w, _, he⟩ := (rankOneRSS_min S T).1
    rw [← he]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨h, sub_nonneg.mpr (diagonal_le _ _ _).2, ?_⟩
  unfold lrStatistic
  unfold gramMinus at h
  linarith only [h]

private theorem fitColumn_dot (S T : ι → ℝ) (a b c d : ℝ) :
    colDot (fitColumn S T a b) (fitColumn S T c d) =
      a*c*colSq S + (a*d+b*c)*colDot S T + b*d*colSq T := by
  unfold colDot fitColumn colSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem transform_scalar (x q z a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1) :
    gramMinus (a ^ 2*x + 2*a*b*z + b ^ 2*q)
      (b ^ 2*x + 2*b*(-a)*z + (-a) ^ 2*q) (a*b*x + (a*(-a)+b*b)*z + b*(-a)*q) =
      gramMinus x q z := by
  have ht : a ^ 2*x + 2*a*b*z + b ^ 2*q + (b ^ 2*x + 2*b*(-a)*z + (-a) ^ 2*q) =
      x + q := by linarith only [congrArg (fun t : ℝ => t * (x + q)) hu]
  have hd : (a ^ 2*x + 2*a*b*z + b ^ 2*q - (b ^ 2*x + 2*b*(-a)*z + (-a) ^ 2*q)) ^ 2 +
      4 * (a*b*x + (a*(-a)+b*b)*z + b*(-a)*q) ^ 2 = (x - q) ^ 2 + 4 * z ^ 2 := by
    calc
      _ = (a ^ 2 + b ^ 2) ^ 2 * ((x - q) ^ 2 + 4 * z ^ 2) := by ring
      _ = _ := by rw [hu, one_pow, one_mul]
  unfold gramMinus gramPlus
  rw [ht, hd]

/-- The column transformation in `cor:small` preserves the residual eigenvalue.
Use a/R, b/R when R > 0 and the pair (0,1) when R = 0. -/
theorem gramMinus_reflection (S T : ι → ℝ) (v w : ℝ) (hu : v ^ 2 + w ^ 2 = 1) :
    gramMinus (colSq (fitColumn S T v w)) (colSq (fitColumn S T w (-v)))
      (colDot (fitColumn S T v w) (fitColumn S T w (-v))) =
        gramMinus (colSq S) (colSq T) (colDot S T) := by
  rw [fitColumn_sq, fitColumn_sq, fitColumn_dot]
  exact transform_scalar _ _ _ _ _ hu

/-- Section `sec:clrt`, equation `eq:boundary`. The residual after projecting
S onto T has squared length d = x − z²/q for q > 0. -/
theorem projection_sq (S T : ι → ℝ) (hq : 0 < colSq T) :
    colSq (fun i => S i - (colDot S T / colSq T) * T i) =
      colSq S - (colDot S T) ^ 2 / colSq T := by
  have hf : (fun i => S i - (colDot S T / colSq T) * T i) =
      fitColumn S T 1 (-(colDot S T / colSq T)) := by
    funext i
    simp [fitColumn, sub_eq_add_neg]
  rw [hf, fitColumn_sq]
  field_simp
  ring

/-- Corollary `cor:small`. Fitting W exactly and projecting V onto W
bounds the residual sum of squares. -/
theorem gramMinus_projection_le (W V : ι → ℝ) :
    gramMinus (colSq W) (colSq V) (colDot W V) ≤
      colSq (fun i => V i - (colDot W V / colSq W) * W i) := by
  obtain ⟨m, v, w, hu, hW, hV⟩ := normalize_rank_one W 1 (colDot W V / colSq W)
  apply (rankOneRSS_min W V).2
  exact ⟨m, v, w, hu, by simp [rankOneRSS, colSq, hW, hV]⟩

private theorem rankOneRSS_lower (S T m : ι → ℝ) (a b : ℝ) :
    gramMinus (colSq S) (colSq T) (colDot S T) ≤ rankOneRSS S T m a b := by
  obtain ⟨n, v, w, hu, h₁, h₂⟩ := normalize_rank_one m a b
  apply (rankOneRSS_min S T).2
  exact ⟨n, v, w, hu, by simp only [rankOneRSS, h₁, h₂]⟩

private theorem rankOneRSS_continuous (S T m : ι → ℝ) (a : ℝ) :
    Continuous (fun b => rankOneRSS S T m a b) := by
  unfold rankOneRSS
  apply continuous_finsetSum
  intro i _
  exact continuous_const.add ((continuous_const.sub (continuous_id.mul continuous_const)).pow 2)

/-- Section `sec:clrt` and the excluded slope after `eq:experiment`.
On deleting the unattainable line, the supremum of Gaussian log-likelihood
still equals the null maximum plus half the statistic. Attainment is only
required in the closure. The arbitrary vector m absorbs first-stage strength. -/
theorem gaussian_loglikelihood_sup (S T : ι → ℝ) (K slope : ℝ) :
    IsLUB {l | ∃ (m : ι → ℝ) (a b : ℝ), (a = 0 ∨ b ≠ slope*a) ∧
        K - rankOneRSS S T m a b / 2 = l}
      (K - colSq S / 2 + lrStatistic (colSq S) (colSq T) (colDot S T) / 2) := by
  constructor
  · rintro _ ⟨m, a, b, _, rfl⟩
    have h := rankOneRSS_lower S T m a b
    unfold gramMinus at h
    unfold lrStatistic
    linarith only [h]
  · intro U hU
    obtain ⟨m, v, w, _, he⟩ := (rankOneRSS_min S T).1
    have hclosed : IsClosed {b | K - rankOneRSS S T m v b / 2 ≤ U} :=
      isClosed_le (continuous_const.sub ((rankOneRSS_continuous S T m v).div_const 2))
        continuous_const
    have hsub : {slope*v}ᶜ ⊆ {b | K - rankOneRSS S T m v b / 2 ≤ U} :=
      fun b hb => hU ⟨m, v, b, Or.inr hb, rfl⟩
    have hw : K - rankOneRSS S T m v w / 2 ≤ U :=
      closure_minimal hsub hclosed (dense_compl_singleton (slope*v) w)
    rw [he] at hw
    unfold gramMinus at hw
    unfold lrStatistic
    linarith only [hw]

end Columns

end CLRT
