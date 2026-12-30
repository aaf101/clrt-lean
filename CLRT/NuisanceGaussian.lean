module

public import CLRT.Nuisance

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Nuisance
open Scale GaussianLimit

variable {k : ℕ} {τ M A : ℝ} (i : Fin k) (μ : FinitePrior Alt)

private def encode : μ.indices ↪ ℕ :=
  (Fintype.equivFin μ.indices).toEmbedding.trans Fin.valEmbedding

private def support := Finset.univ.map (encode μ)

private def w (A τ B : ℝ) : ℕ → ℝ :=
  Function.extend (encode μ) (fun x => derivativeWeight i A μ x / mass i μ A τ B) (fun _ => 0)

private def u (B : ℝ) : ℕ → ℝ :=
  Function.extend (encode μ) (fun x => x.val.b / B) (fun _ => 0)

private theorem w_encode (A τ B : ℝ) (x : μ.indices) :
    w i μ A τ B (encode μ x) = derivativeWeight i A μ x / mass i μ A τ B :=
  (encode μ).injective.extend_apply _ _ x

private theorem u_encode (B : ℝ) (x : μ.indices) :
    u μ B (encode μ x) = x.val.b / B :=
  (encode μ).injective.extend_apply _ _ x

private theorem normalization (hA : 0 < A) (τ B : ℝ) :
    (∑ j ∈ support μ, w i μ A τ B j * Real.exp (-τ * (u μ B j)^2 / 2)) = 1 := by
  simp only [support, Finset.sum_map, w_encode, u_encode, div_mul_eq_mul_div,
    ← Finset.sum_div]
  exact div_self (mass_pos i μ hA τ B).ne'

private theorem w_nonneg (hA : 0 < A) (τ B : ℝ) (j : ℕ) (hj : j ∈ support μ) :
    0 ≤ w i μ A τ B j := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hj
  rw [w_encode]
  exact div_nonneg (weight_nonneg i μ hA x) (mass_pos i μ hA τ B).le

private theorem u_nonneg {B : ℝ} (hB : 0 < B) (j : ℕ) (hj : j ∈ support μ) :
    0 ≤ u μ B j := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hj
  rw [u_encode]
  exact div_nonneg x.val.hb hB.le

private theorem growth_encoded (hA : 0 < A) (hτ : 0 < τ) (hM : 0 < M)
    {m : ℕ} (hm : Best i μ A τ M m) (x : ℝ) (hx : 0 ≤ x) :
    (∑ j ∈ support μ with u μ (2^m) j ≤ x, w i μ A τ (2^m) j) ≤ K τ M * (1+x)^M := by
  have hB : (0:ℝ) < 2^m := by positivity
  simp only [support, Finset.filter_map, Finset.sum_map, Function.comp_def, w_encode, u_encode,
    div_le_iff₀ hB, ← Finset.sum_div]
  exact growth i μ hA hτ hM hm x hx

/-- `eq:gaussian-transform`. Here the rescaled weights are the actual
derivative weights, with the chosen normalization h_A = s_A(B). -/
def transform (A τ B : ℝ) (z : ℂ × ℂ) :=
  ∑ x : μ.indices, ((derivativeWeight i A μ x / mass i μ A τ B : ℝ) : ℂ) *
    Complex.exp (-(τ * z.1) * ((x.val.b / B : ℝ) : ℂ)^2 / 2) *
    Complex.cos (Complex.sqrt (τ * z.1) * z.2 * ((x.val.b / B : ℝ) : ℂ))

private theorem average_eq (A τ B : ℝ) :
    average τ (support μ) (w i μ A τ B) (u μ B) = transform i μ A τ B := by
  funext z
  simp only [GaussianLimit.average, support, Finset.sum_map, w_encode, u_encode, transform]

/-- `eq:gaussian-transform`. At the time used to force the scale to
equal one, the transform is exactly the ratio of consecutive masses. -/
theorem transform_four (A τ B : ℝ) :
    transform i μ A τ B (4,0) = ((mass i μ A τ (B/2) / mass i μ A τ B : ℝ) : ℂ) := by
  unfold transform
  rw [show mass i μ A τ (B/2) =
    ∑ x : μ.indices, derivativeWeight i A μ x * Real.exp (-τ * (x.val.b / (B/2))^2 / 2) from rfl,
    Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [mul_zero,zero_mul,Complex.cos_zero,mul_one,
    ← div_mul_eq_mul_div,Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

variable {μs : ℕ → FinitePrior Alt} {a : ℕ → ℝ} {m : ℕ → ℕ}

/-- `eq:scale-growth` and `eq:gaussian-transform`. For the derivative
weights and any maximizing scales, extract a single holomorphic limit
with all directional derivatives and the required bound at small times. -/
theorem transform_limit (hτ : 0 < τ) (hM : 0 < M) (ha : ∀ l, 0 < a l)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l)) :
    ∃ (p : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧ DifferentiableOn ℂ f domain ∧
      f (1, 0) = 1 ∧ (∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)) ∧
      (∀ vs : List (ℂ × ℂ), TendstoLocallyUniformlyOn
        (fun n => partials vs (transform i (μs (p n)) (a (p n)) τ (2^m (p n))))
        (partials vs f) atTop domain) ∧
      ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖f (t, y)‖ ≤ C * t ^ (-(M/2)) := by
  have h := gaussian_limit_of_scaleGrowth (s := fun n => support (μs n))
    (w := fun n => w i (μs n) (a n) τ (2^m n)) (u := fun n => u (μs n) (2^m n))
    hτ (K_pos τ M).le hM.le
    (fun n => w_nonneg i (μs n) (ha n) τ (2^m n))
    (fun n => u_nonneg (μs n) (show (0:ℝ) < 2^m n by positivity))
    (fun n => growth_encoded i (μs n) (ha n) hτ hM (hm n))
    (fun n => normalization i (μs n) (ha n) τ (2^m n))
  simpa only [average_eq] using h

/-- `eq:profile`. Once each subsequence admits a further limit with
the first eigenfunction's time dependence at y = 0, the maximizing
nuisance scale equals one eventually. -/
theorem eventually_one {lam : ℝ} (hM : 3 < M) (hlam : lam < 1)
    (ha : ∀ l, 0 < a l) (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hextract : ∀ p : ℕ → ℕ, StrictMono p → ∃ v : ℕ → ℕ, StrictMono v ∧
      Tendsto (fun n => transform i (μs (p (v n))) (a (p (v n))) τ
        (2^m (p (v n))) (4,0)) atTop (𝓝 (((4:ℝ)^(-1/2-lam) : ℝ) : ℂ))) :
    ∀ᶠ l in atTop, (2:ℝ)^m l = 1 := by
  apply fixed_dyadic_scale (fun l => mass i (μs l) (a l) τ) m hM hlam
    (fun l => mass_pos i _ (ha l) _ _) hm
  intro p hp
  obtain ⟨v, hv, ht⟩ := hextract p hp
  refine ⟨v,hv,?_⟩
  simpa only [Function.comp_def, transform_four, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp ht

end CLRT.Nuisance
