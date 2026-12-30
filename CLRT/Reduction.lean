module

public import CLRT.Mixture

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT

/-- `eq:gain`. The exponent from any nonnegative tilt implies the
stated gain floor, with the same constant δ. -/
theorem remove_tilt {δ τ : ℝ} (hd : 0 < δ) (ht : 0 ≤ τ) (a b : ℝ) :
    gainFloor δ a b ≤ δ * a ^ 2 * Real.exp (-(1 - τ) * (a ^ 2 + b ^ 2) / 2) := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd.le (sq_nonneg _))
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg ht (add_nonneg (sq_nonneg a) (sq_nonneg b))]

variable {k : ℕ}

/-- `sec:dual`. Transport the product-space construction across an
equality of central probability laws. -/
private theorem build_of_factor {ν : Measure (ℝ × ℝ)} {μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ht : StrictAntiOn (Rearrange.tail μ) (Ici 0)) {P : Measure Data}
    (he : P = ν.prod μ) {α ξ τ : ℝ} (hξ : 0 ≤ ξ) {F : ℝ → ℝ}
    (φ : Test Data) (hb : φ.Binary)
    (hφ : φ.reject ∈ calibratedTests P coordQ α (agreement ξ) φ.reject)
    (h : KernelConditions P F) (hp : PositiveDual P φ α ξ τ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ χ : Test Data, χ.Binary ∧
      χ.reject ∈ calibratedTests P coordQ α (agreement ξ) φ.reject ∧
      ∀ i : Alt, δ * i.a ^ 2 * Real.exp (-(1 - τ) * (i.a ^ 2 + i.b ^ 2) / 2) ≤
        kernelGain P F φ.reject χ.reject i := by
  subst P
  exact binary_floor_of_positive_dual ν μ ht hξ φ hb hφ h hp

/-- `thm:main`. The witnessing rule must be a function of the three
statistics, which implies both symmetries. Agreement is pointwise.
The same δ and ψ apply to all means, including the omitted line. -/
structure Improvement (k : ℕ) (α ξ : ℝ) (φ ψ : Test Data) (δ : ℝ) : Prop where
  positive : 0 < δ
  binary : ψ.Binary
  agree : ∀ S T : Fin k → ℝ, gramMinus (colSq S) (colSq T) (colDot S T) ≤ ξ →
    (asTest ψ k).reject (S,T) = (asTest φ k).reject (S,T)
  size : CondSimilar α (asTest ψ k)
  gain : ∀ a b : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → a ≠ 0 →
    gainFloor δ a b ≤ meanPower ψ a b u - meanPower φ a b u

/-- `sec:dual`. The proof given `lem:positive`, for any calibrated binary
statistic-based rule and the actual pair of independent Gaussian columns. -/
theorem improvement_of_positive_dual (j : Fin k) {ν : Measure (ℝ × ℝ)} {μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ht : StrictAntiOn (Rearrange.tail μ) (Ici 0)) (he : centralData k = ν.prod μ)
    {α ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ)
    (φ : Test Data) (hb : φ.Binary)
    (hφ : φ.reject ∈ calibratedTests (centralData k) coordQ α (agreement ξ) φ.reject)
    (hp : PositiveDual (centralData k) φ α ξ τ (kernel_conditions j)) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement k α ξ φ ψ δ := by
  obtain ⟨δ, hd, ψ, hψ, hc, hi⟩ :=
    build_of_factor ht he hξ φ hb hφ (kernel_conditions j) hp
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  refine ⟨ψ, δ, hd, hψ, agreement_columns hc.2.2.1, calibrated_condSimilar hk ψ hc, ?_⟩
  intro a b u hu ha
  let i : Alt := ⟨|a|, |b|, abs_pos.mpr ha, abs_nonneg b⟩
  have h := (remove_tilt hd hτ i.a i.b).trans (hi i)
  rw [mixture_gain j i hu φ ψ] at h
  simpa only [i, meanPower_abs _ _ _ hu, gainFloor, sq_abs] using h

/-- `eq:experiment`. The first-stage vector here is already in whitened
coordinates. This preserves zero versus nonzero first stages. -/
def structuralLaw (C : Coordinates) (k : ℕ) (θ : ℝ × (Fin k → ℝ)) : Measure (Columns k) :=
  columnsLaw ((C.r₁ * (θ.1 - C.β₀)) • θ.2) ((C.r₂ + C.r₃ * (θ.1 - C.β₀)) • θ.2)

def strength (v : Fin k → ℝ) := Real.sqrt (colSq v)

theorem strength_sq (v : Fin k → ℝ) : strength v ^ 2 = colSq v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem strength_zero_iff (v : Fin k → ℝ) : strength v = 0 ↔ v = 0 := by
  rw [← colSq_eq_zero v, ← strength_sq, sq_eq_zero_iff]

theorem direction_unit {v : Fin k → ℝ} (hv : v ≠ 0) : colSq (direction v) = 1 := by
  have hr : strength v ≠ 0 := mt (strength_zero_iff v).mp hv
  change colSq ((strength v)⁻¹ • v) = 1
  rw [colSq_smul, ← strength_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]

theorem structural_power (C : Coordinates) (φ : Test Data) (β : ℝ) {v : Fin k → ℝ}
    (hv : v ≠ 0) :
    power (structuralLaw C k) (asTest φ k) (β,v) =
      meanPower φ (C.a β (strength v)) (C.b β (strength v)) (direction v) := by
  have hr : strength v ≠ 0 := mt (strength_zero_iff v).mp hv
  have he (d : ℝ) : (strength v * d) • direction v = d • v := by
    change (strength v * d) • ((strength v)⁻¹ • v) = d • v
    rw [smul_smul, mul_comm (strength v) d, mul_assoc, mul_inv_cancel₀ hr, mul_one]
  simp only [power, structuralLaw, meanPower, Coordinates.a, Coordinates.b, mul_assoc, he]

private theorem zero_signal_power (C : Coordinates) (φ : Test Data) {α : ℝ}
    (hφ : CondSimilar α (asTest φ k)) (β : ℝ) (v : Fin k → ℝ)
    (h : C.a β (strength v) = 0) :
    power (structuralLaw C k) (asTest φ k) (β,v) = α := by
  have he : (C.r₁ * (β - C.β₀)) • v = 0 := by
    by_cases hv : v = 0
    · simp [hv]
    · have hb : β = C.β₀ := by
        by_contra hx
        exact (C.identified_iff _ _).mpr ⟨mt (strength_zero_iff _).mp hv, hx⟩ h
      simp [hb]
  simp only [power, structuralLaw, he]
  exact condSimilar_null hφ _

/-- `thm:main`. The uniform gain in the reduced experiment yields risk
dominance for every structural parameter, including the unidentified case.
The competing class for admissibility consists of all randomized tests. -/
theorem Improvement.dominates {α ξ δ : ℝ} {φ ψ : Test Data}
    (imp : Improvement k α ξ φ ψ δ) (j : Fin k) (C : Coordinates)
    (hφ : CondSimilar α (asTest φ k)) :
    Dominates (structuralLaw C k) (fun θ => θ.1 = C.β₀) (asTest ψ k) (asTest φ k) := by
  apply dominates_of_gain _ _ _ _ (fun θ => C.a θ.1 (strength θ.2))
    (fun θ => C.b θ.1 (strength θ.2)) imp.positive
  · intro θ h
    simp [Coordinates.a, h]
  · let v : Fin k → ℝ := Pi.single j 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h j
      simp [v] at this
    exact ⟨(C.β₀ + 1, v), (C.identified_iff _ _).mpr
      ⟨mt (strength_zero_iff _).mp hv, by simp⟩⟩
  · rintro ⟨β, v⟩ h
    exact (zero_signal_power C ψ imp.size β v h).trans (zero_signal_power C φ hφ β v h).symm
  · rintro ⟨β, v⟩ h
    have hv : v ≠ 0 := mt (strength_zero_iff v).mpr ((C.identified_iff β _).mp h).1
    rw [structural_power C ψ β hv, structural_power C φ β hv]
    exact imp.gain _ _ _ (direction_unit hv) h

end CLRT
