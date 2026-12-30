module

public import CLRT.Floor
public import CLRT.RateClasses

/-!
# Averaging the lower bound under fixed coefficient weights

The first shift divided by R depends only on the coefficient. Its
square is at most one and is positive away from the null, giving
a strictly positive coefficient in the average lower bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Floor
open FirstOrder Inversion

variable {α ξ : ℝ} {w : ℝ → ℝ}

/-- `thm:log` and `eq:uniformsharp`. The single binary lower bound
continues to hold at the threshold `alphaZero`. -/
theorem sharp_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (ht : α ≤ alphaZero) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
        a^2 * Real.exp (-(1/4+ε)*R^2) ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u := by
  have hc : 1 ≤ zStar hα ^ 2 := not_lt.mp (mt (threshold_regimes hα).2.2.mpr ht.not_gt)
  exact uniform_lower n hα hξ hc (zStar_cdf hα)

/-- The constant `m_R/R²` under the coefficient weights of
`prop:firstorder`, as used following `eq:uniformsharp`. -/
def kappa (C : Coordinates) (w : ℝ → ℝ) :=
  ∫ β, (coefficient C β).1^2*w β

/-- `eq:uniformsharp`. The second moment of the signed shift is
exactly proportional to squared signal length for a fixed density. -/
theorem coefficient_moment (C : Coordinates) (w : ℝ → ℝ) (R : ℝ) :
    (∫ β, (R*(coefficient C β).1)^2*w β) = kappa C w * R^2 := by
  unfold kappa
  simp_rw [mul_pow,mul_assoc (R^2)]
  rw [integral_const_mul,mul_comm]

private theorem density_int (hi : (∫ β, w β) = 1) : Integrable w volume := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans hi)

private theorem moment_integrable (C : Coordinates) (hi : (∫ β, w β) = 1) :
    Integrable (fun β => (coefficient C β).1^2*w β) volume := by
  refine (density_int hi).bdd_mul (c := 1)
    ((coefficient_continuous C).fst.pow 2).aestronglyMeasurable (ae_of_all _ fun β => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (coefficient_unit C β)

/-- `eq:uniformsharp`. Every nonnegative coefficient density of mass
one puts positive mass on the identified alternatives. -/
theorem kappa_pos (C : Coordinates) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) : 0 < kappa C w := by
  have h : ∀ β, 0 ≤ (coefficient C β).1^2*w β := fun β => mul_nonneg (sq_nonneg _) (hn β)
  refine lt_of_le_of_ne (integral_nonneg h) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ h) (moment_integrable C hi)).mp he.symm
  have hw : w =ᵐ[volume] 0 := by
    filter_upwards [hz,(show ∀ᵐ β : ℝ, β ≠ C.β₀ by simp [ae_iff])] with β hβ hb
    have hh : (coefficient C β).1 ≠ 0 :=
      div_ne_zero ((C.identified_iff β 1).mpr ⟨one_ne_zero,hb⟩) (axisNorm_pos C β).ne'
    exact (mul_eq_zero.mp hβ).resolve_left (pow_ne_zero _ hh)
  have h₀ := integral_congr_ae hw
  simp [hi] at h₀

/-- `sec:rates`. A feasible test's weighted power gain is bounded by
the supremum over the entire comparison class. -/
theorem le_A (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) {ψ : Test (Columns (n+2))}
    (hf : Rates.feasible C n hα ψ) (R : ℝ) :
    fixedWAP C w ψ R - fixedWAP C w (clrtLevel n hα).1 R ≤ Rates.A C n hα w R := by
  refine le_csSup ?_ ⟨ψ,hf,rfl⟩
  refine ⟨1,?_⟩
  rintro x ⟨χ,hχ,rfl⟩
  have hu := Oracle.wap_gain (0 : Fin (n+2)) C hn hi χ (clrtLevel n hα).1 R
    (F := fun _ => 1) ((density_int hi).const_mul 1) (fun a b _ u hu =>
      ⟨Rates.feasible_nonneg hχ a b u hu, (Rates.gain_mem _ _ _).2⟩)
  simpa only [one_mul,hi] using hu.2

private theorem average_lower_at {k : ℕ} (j : Fin k) {a b L : ℝ}
    {ψ φ : Test (Columns k)}
    (h : ∀ u : Fin k → ℝ, colSq u = 1 → L ≤ Rates.gain (columnsLaw (a • u) (b • u)) ψ φ) :
    L ≤ avgMiss φ (a,b) - avgMiss ψ (a,b) := by
  have ht : ∀ᵐ u ∂directions k, L ≤ missAt φ (a,b) u - missAt ψ (a,b) u := by
    refine (directions_unit j).mono fun u hu => ?_
    rw [missAt,missAt,sub_sub_sub_cancel_left]
    exact h u hu
  have he := integral_mono_ae (integrable_const L)
    ((missAt_int φ (a,b)).sub (missAt_int ψ (a,b))) ht
  rw [integral_const,probReal_univ,one_smul,integral_sub' (missAt_int _ _) (missAt_int _ _)] at he
  exact he

private theorem weighted_profile_integrable {k : ℕ} (C : Coordinates)
    (hi : (∫ β, w β) = 1) (ψ : Test (Columns k)) (R : ℝ) :
    Integrable (fun β => profile ψ R (coefficient C β)*w β) volume := by
  refine (density_int hi).bdd_mul (c := 1)
    ((profile_meas ψ R).comp (coefficient_continuous C).measurable).aestronglyMeasurable
    (ae_of_all _ fun β => ?_)
  have hb : profile ψ R (coefficient C β) ∈ Icc (0:ℝ) 1 := avgMiss_mem _ _
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

/-- `eq:uniformsharp`. Integrate a common `a²` lower bound over the
unit directions and the structural coefficient density at one radius. -/
theorem fixed_wap_lower {k : ℕ} (j : Fin k) (C : Coordinates)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) {R d : ℝ}
    {ψ φ : Test (Columns k)}
    (hg : ∀ a b : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → a^2+b^2 = R^2 →
      a^2*d ≤ Rates.gain (columnsLaw (a • u) (b • u)) ψ φ) :
    kappa C w * R^2*d ≤ fixedWAP C w ψ R - fixedWAP C w φ R := by
  have he : fixedWAP C w ψ R - fixedWAP C w φ R =
      averageError C w φ R - averageError C w ψ R := by
    rw [error_eq C hi,error_eq C hi,sub_sub_sub_cancel_left]
  rw [he,averageError,averageError,← integral_sub (weighted_profile_integrable C hi φ R)
    (weighted_profile_integrable C hi ψ R),← coefficient_moment,← integral_mul_const]
  have hs : Integrable (fun β => (R*(coefficient C β).1)^2*w β) volume := by
    simp_rw [mul_pow,mul_assoc]
    exact (moment_integrable C hi).const_mul _
  apply integral_mono (hs.mul_const d)
    ((weighted_profile_integrable C hi φ R).sub (weighted_profile_integrable C hi ψ R))
  intro β
  have ht : (R*(coefficient C β).1)^2+(R*(coefficient C β).2)^2 = R^2 := by
    rw [mul_pow,mul_pow,← mul_add,coefficient_unit,mul_one]
  have hb := average_lower_at j (fun u hu => hg _ _ u hu ht)
  simp only [Pi.sub_apply,← sub_mul,mul_right_comm _ (w β) d]
  exact mul_le_mul_of_nonneg_right hb (hn β)

/-- `eq:uniformsharp`. One binary witness works at every radius above
the tolerance-dependent threshold, simultaneously for all structural
coordinate maps and all coefficient densities. -/
theorem sharp_average_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (ht : α ≤ alphaZero) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Coordinates) (w : ℝ → ℝ),
        (∀ β, 0 ≤ w β) → (∫ β, w β) = 1 →
        kappa C w * R^2 * Real.exp (-(1/4+ε)*R^2) ≤
          fixedWAP C w (asTest ψ (n+2)) R - fixedWAP C w (clrtLevel n hα).1 R := by
  obtain ⟨ψ,δ,hψ,hg⟩ := sharp_lower n hα hξ ht
  refine ⟨ψ,δ,hψ,?_⟩
  intro ε hε
  filter_upwards [hg ε hε] with R hR
  intro C w hn hi
  have hf : Rates.feasible C n hα (asTest ψ (n+2)) :=
    (hψ.dominates 0 C (known_clrt_condSimilar n hα)).1
  apply fixed_wap_lower 0 C hn hi
  intro a b u hu hab
  by_cases ha : a = 0
  · subst a
    rw [zero_pow two_ne_zero,zero_mul]
    exact Rates.feasible_nonneg hf 0 b u hu
  exact hR a b u hu ha hab

/-- `eq:logpower`. The lower hypothesis for `Rates.power_limits` with
the actual supremum over all feasible tests and a strictly positive
coefficient moment, including the case `α = alphaZero`. -/
theorem average_lower (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      κ * R^2 * Real.exp (-(1/4+ε)*R^2) ≤ Rates.A C n hα w R := by
  obtain ⟨ψ,δ,hψ,hg⟩ := sharp_average_lower n hα le_rfl ht
  have hf : Rates.feasible C n hα (asTest ψ (n+2)) :=
    (hψ.dominates 0 C (known_clrt_condSimilar n hα)).1
  refine ⟨kappa C w,kappa_pos C hn hi,?_⟩
  intro ε hε
  filter_upwards [hg ε hε] with R hR
  exact (hR C w hn hi).trans (le_A C n hα hn hi hf R)

end CLRT.Floor
