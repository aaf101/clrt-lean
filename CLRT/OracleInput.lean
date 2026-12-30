module

public import CLRT.Proposition

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Oracle
open Conditional (gaussian)
variable {k : ℕ}

def X (u : Fin k → ℝ) (p : Columns k) := colDot u p.1

theorem measurable_X (u : Fin k → ℝ) : Measurable (X u) := by unfold X colDot; fun_prop

theorem integrable_exp (u m : Fin k → ℝ) (a : ℝ) :
    Integrable (fun p => Real.exp (a * X u p)) (columnsLaw 0 m) := by
  simpa only [columnsLaw, X, colDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] using
    (integrable_exp_dot (a • u)).comp_fst (gaussian m)

theorem integrable_X (u m : Fin k → ℝ) : Integrable (X u) (columnsLaw 0 m) := by
  apply ((integrable_exp u m 1).add (integrable_exp u m (-1))).mono'
    (measurable_X u).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply, one_mul, neg_mul]
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (X u p), Real.add_one_le_exp (-X u p),
    Real.exp_pos (X u p), Real.exp_pos (-X u p)]

theorem integrable_lr (u m : Fin k → ℝ) (a : ℝ) :
    Integrable (fun p => Real.exp (a * X u p - a ^ 2 / 2)) (columnsLaw 0 m) := by
  simp_rw [Real.exp_sub]
  exact (integrable_exp u m a).div_const _

/-- `cor:rate`. With the T law fixed, all variation in the likelihood
ratio comes from the projection onto the true direction. -/
theorem projected_tilt (u : Fin k → ℝ) (hu : colSq u = 1)
    (m : Fin k → ℝ) (ψ : Test (Columns k)) (a : ℝ) :
    (∫ p, ψ.reject p ∂columnsLaw (a • u) m) =
      ∫ p, ψ.reject p * Real.exp (a * X u p - a^2/2) ∂columnsLaw 0 m := by
  have hm : Measurable (fun s => ∫ t, ψ.reject (s,t) ∂gaussian m) :=
    ψ.measurable.stronglyMeasurable.integral_prod_right'.measurable
  unfold columnsLaw
  rw [integral_prod _ (ψ.integrable _), column_tilt _ hm, colSq_smul, hu, mul_one,
    integral_prod _ (ψ.mul_integrable (integrable_lr u m a)), ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [X, colDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
    integral_mul_const, sub_eq_add_neg, Real.exp_add, neg_div]
  ring

theorem odd_moment (u m : Fin k → ℝ) (φ : Test (Columns k))
    (he : ∀ S T, φ.reject (-S,T) = φ.reject (S,T)) :
    (∫ p, φ.reject p * X u p ∂columnsLaw 0 m) = 0 := by
  let R := Prod.map (Neg.neg : (Fin k → ℝ) → _) (id : (Fin k → ℝ) → _)
  have hR : Measurable R := measurable_neg.prodMap measurable_id
  have hg : (gaussian (0 : Fin k → ℝ)).map Neg.neg = gaussian 0 := by
    have h : (gaussian (0 : Fin k → ℝ)).map Neg.neg = gaussian (-0) :=
      rotate_shift (LinearIsometryEquiv.neg ℝ (E := Vec k)) 0
    rwa [neg_zero] at h
  have hr : (columnsLaw 0 m).map R = columnsLaw 0 m := by
    unfold columnsLaw R
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, hg, Measure.map_id]
  have h := integral_map_of_stronglyMeasurable (μ := columnsLaw 0 m) hR
    (φ.measurable.mul (measurable_X u)).stronglyMeasurable
  rw [hr] at h
  simp only [R, Prod.map, id_eq, Pi.mul_apply, he, X, colDot, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, integral_neg] at h
  unfold X colDot
  linarith

private def profile (u : Fin k → ℝ) (τ : Test (Columns k)) (x y : ℝ) :=
  ∫ p, τ.reject p ∂columnsLaw (x • u) (y • u)

private theorem profile_cont (u : Fin k → ℝ) (τ : Test (Columns k)) (x : ℝ) :
    Continuous (profile u τ x) := by
  have h := (continuous_power τ).comp
    (show Continuous (fun y : ℝ => (x • u, y • u)) by fun_prop)
  unfold profile
  simpa only [Function.comp_def] using h

private theorem profile_id (C : Coordinates) (u : Fin k → ℝ) (τ : Test (Columns k)) (β w : ℝ) :
    power (structuralLaw C k) τ (β, w • u) = profile u τ (C.a β w) (C.b β w) := by
  simp only [power, structuralLaw, profile, Coordinates.a, Coordinates.b, smul_smul]
  rw [show C.r₁ * (β - C.β₀) * w = w * C.r₁ * (β - C.β₀) by ring,
    mul_comm _ w]

/-- `cor:rate`. The gain is nonnegative even on the omitted line and
zero at every null mean of T. The competitor need not be invariant. -/
theorem all_shifts (C : Coordinates) {α : ℝ} {ψ φ : Test (Columns k)}
    (hs : CondSimilar α φ) (hw : WeaklyImproves (structuralLaw C k)
      (fun θ => θ.1 = C.β₀) ψ φ) (u : Fin k → ℝ) (a b : ℝ) :
    (∫ p, φ.reject p ∂columnsLaw (a • u) (b • u)) ≤
      ∫ p, ψ.reject p ∂columnsLaw (a • u) (b • u) := by
  have hi := similar_of_weak_improvement C hs hw
  by_cases hz : a = 0
  · subst a
    have h := hi (C.β₀, C.r₂⁻¹ • (b • u)) rfl
    simp only [power, structuralLaw, sub_self, mul_zero, zero_smul, add_zero,
      smul_inv_smul₀ C.hr₂] at h
    rw [zero_smul, h, condSimilar_null hs]
  refine C.extend_to_line (profile u φ) (profile u ψ) hz (profile_cont u φ a)
    (profile_cont u ψ a) ?_ b
  intro β w hβ ha
  have h := ((weaklyImproves_iff _ _ _ _).mp hw).2 (β, w • u) hβ
  rw [profile_id, profile_id, ha] at h
  exact h

/-- A bounded test whose rejection probability is one half plus one
half the signed difference of the original rejection probabilities. -/
def difference (ψ φ : Test (Columns k)) : Test (Columns k) where
  reject p := (1 + ψ.reject p - φ.reject p) / 2
  measurable := ((measurable_const.add ψ.measurable).sub φ.measurable).div_const _
  bounds p := by
    constructor <;> linarith [(ψ.bounds p).1, (ψ.bounds p).2, (φ.bounds p).1, (φ.bounds p).2]

theorem difference_power (ψ φ : Test (Columns k)) (s t : Fin k → ℝ) :
    (∫ p, (difference ψ φ).reject p ∂columnsLaw s t) =
      (1 + (∫ p, ψ.reject p ∂columnsLaw s t) - (∫ p, φ.reject p ∂columnsLaw s t)) / 2 := by
  have hi : Integrable (fun p => 1 + ψ.reject p) (columnsLaw s t) :=
    (integrable_const _).add (ψ.integrable _)
  simp only [difference, integral_div, integral_sub hi (φ.integrable _),
    integral_add (integrable_const _) (ψ.integrable _), integral_const, probReal_univ, one_smul]

theorem difference_moment (ψ φ : Test (Columns k)) (u m : Fin k → ℝ) :
    (∫ p, (difference ψ φ).reject p * X u p ∂columnsLaw 0 m) =
      ((∫ p, X u p ∂columnsLaw 0 m) + (∫ p, ψ.reject p * X u p ∂columnsLaw 0 m) -
        (∫ p, φ.reject p * X u p ∂columnsLaw 0 m)) / 2 := by
  have h := integrable_X u m
  have hi : Integrable (fun p => X u p + ψ.reject p * X u p) (columnsLaw 0 m) :=
    h.add (ψ.mul_integrable h)
  rw [← integral_add h (ψ.mul_integrable h), ← integral_sub hi (φ.mul_integrable h),
    ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [difference]
  ring

end CLRT.Oracle
