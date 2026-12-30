import CLRT

/-!
# Checks of the CLRT results at dimension and level boundaries

From the Lean project directory, build CLRT and run
`lake env lean Checks/BoundaryCases.lean`. This file imports the completed
proofs. No theorem of the paper depends on these applications.
-/

open Set Matrix MeasureTheory CLRT
open scoped MatrixOrder
noncomputable section

namespace CheckCLRT

/-- The first k rows form the identity. The last two rows are zero,
giving exactly two residual degrees of freedom in `thm:estimated`. -/
def Z (k : ℕ) : Matrix (Fin (k+2)) (Fin k) ℝ :=
  fun i j => if j.castAdd 2 = i then 1 else 0

theorem full (k : ℕ) : Function.Injective (Z k).mulVec := by
  intro x y he
  funext j
  have h := congrFun he (j.castAdd 2)
  simpa [mulVec, dotProduct, Z] using h

theorem five : (1/20 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

/-- `lem:positive` at k = 2, α = 0.05, τ = 1/4 and every admissible cutoff. -/
theorem positive (ξ : ℝ) (hξ : 0 ≤ ξ) : DualBound 0 five ξ (1/4) := by
  have hl : (1/20 : ℝ) < alphaZero := lt_trans (by norm_num) Conventional.threshold_decimal.1
  have hc := (threshold_regimes five).1.mp hl
  exact lemma_one 0 five hξ (by linarith) (FirstOrder.zStar_cdf five)
    (by norm_num) (lt_min (by norm_num) (by linarith))

-- In the full-sample classifications the number of instruments is n+1.
-- The known covariance is the identity. The estimated model allows every
-- positive-definite covariance, including when the null coefficient is zero.
def known (n : ℕ) (C : Coordinates) : Prop :=
  Admissible (Raw.samplingLaw 1 (Z (n+1))) (fun p => p.1 = 0)
    (Raw.onSample C (Z (n+1)) (levelRule five n))

def estimated (n : ℕ) (H : Vec (n+1+2) ≃ₗᵢ[ℝ] Vec (n+1+2)) : Prop :=
  Admissible (PlugRaw.law (Z (n+1))) (fun p => p.1 = 0)
    (PlugRaw.rawRule (n:=n) (m:=2) 0 H five)

/-- Check the same admissibility verdict in the two experiments. Each
coordinate map must satisfy the conditions of the corresponding model. -/
def both (n : ℕ) (verdict : Prop → Prop) : Prop :=
  (∃ C : Coordinates, C.β₀ = 0 ∧
    (Raw.columnMatrix C)ᵀ * (1 : Raw.Cov) * Raw.columnMatrix C = 1 ∧
    verdict (known n C)) ∧
  (∃ H : Vec (n+1+2) ≃ₗᵢ[ℝ] Vec (n+1+2),
    (∀ v, rotate H ((Z (n+1)).mulVec v) = Fin.append (Raw.designEquiv _ (full (n+1)) v) 0) ∧
    verdict (estimated n H))

/-- `thm:main` and `thm:estimated` at k = 1. Both tests are admissible. -/
theorem one_instrument : both 0 id := by
  obtain ⟨C,hc,hw,hs⟩ := Raw.theorem_one 0 2 five 1 PosDef.one 0 _ (full 1)
  obtain ⟨H,hH,ht⟩ := PlugRaw.on_sample (n:=0) (m:=2) _ (full 1) 0 le_rfl
  exact ⟨⟨C,hc,hw,of_not_not (fun hn => (by decide : ¬2 ≤ 0+1) (hs.mp hn))⟩,
    ⟨H,hH,of_not_not (fun hn => (by decide : ¬2 ≤ 0+1) ((ht _ five).mp hn))⟩⟩

/-- `thm:main` and `thm:estimated` at k = 2. Both tests are inadmissible. -/
theorem two_instruments : both 1 Not := by
  obtain ⟨C,hc,hw,hs⟩ := Raw.theorem_one 1 2 five 1 PosDef.one 0 _ (full 2)
  obtain ⟨H,hH,ht⟩ := PlugRaw.on_sample (n:=1) (m:=2) _ (full 2) 0 le_rfl
  exact ⟨⟨C,hc,hw,hs.mpr le_rfl⟩,⟨H,hH,(ht _ five).mpr le_rfl⟩⟩

open CLRT.PlugRaw

/-- `sec:recalibration` at k = m = 2. The original nominal 5% rule
overrejects. At the recalibrated index the two rules have size exactly
5%. A single binary competitor works across all nuisance covariances. -/
theorem size_and_dominance :
    ∃ H : Vec 4 ≃ₗᵢ[ℝ] Vec 4,
      (∀ v, rotate H ((Z 2).mulVec v) = Fin.append (Raw.designEquiv _ (full 2) v) (0 : Fin 2 → ℝ)) ∧
      1/20 < rawSize (Z 2) 0 (rawRule (n:=1) (m:=2) 0 H five) ∧
      ∃ γ ∈ Ioo (0 : ℝ) (1/20), ∃ hγ : γ ∈ Ioo (0:ℝ) 1,
        let φ := rawRule (n:=1) (m:=2) 0 H hγ
        ∃ ψ : Test (Columns 4), ψ.Binary ∧
          rawSize (Z 2) 0 φ = 1/20 ∧ rawSize (Z 2) 0 ψ = 1/20 ∧
          (∀ p : Param 2, p.1 = 0 ∨ p.2.1 = 0 → power (law (Z 2)) ψ p = power (law (Z 2)) φ p) ∧
          (∀ p : Param 2, p.1 ≠ 0 → p.2.1 ≠ 0 → power (law (Z 2)) φ p < power (law (Z 2)) ψ p) := by
  obtain ⟨H,hH⟩ := Raw.row_rotation (k:=2) (l:=2) (Z 2) (full 2)
  obtain ⟨γ,hg,hγ,_,hp⟩ := recalibrated_improvement 0 (m:=2) le_rfl five
  obtain ⟨ψ,cmp,_,hφ,hψ⟩ := hp _ (full 2) 0 H hH
  exact ⟨H,hH,rawSize_exceeds (n:=1) (m:=2) _ (full 2) 0 H hH le_rfl five,
    γ,hg,hγ,ψ,cmp.binary,hφ,hψ,cmp.tie,cmp.strict⟩

open Filter Topology ProbabilityTheory

/-- `thm:log` at k = 2 with standard normal coefficient weights. -/
theorem rates_at_five (C : Coordinates) :
    Tendsto (fun R => Real.log (Rates.G C 0 five R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (Rates.I C 0 five R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (Rates.A C 0 five (gaussianPDFReal 0 1) R) / R^2)
      atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (Rates.D C 0 five R) / R^2) atTop (𝓝 (-(1/6))) := by
  have ht : (1/20 : ℝ) < alphaZero := lt_trans (by norm_num) Conventional.threshold_decimal.1
  obtain ⟨hg,hi,ha,hd,_⟩ := Upper.theorem_two C 0 five ht
    (gaussianPDFReal_nonneg 0 1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  exact ⟨hg,hi,ha,hd⟩

/-- The stronger bound at equality in `thm:rates` (i). Derive the
admissible level from the proved Gaussian tail bounds. -/
theorem at_threshold (C : Coordinates) (n : ℕ) :
    ∃ h : alphaZero ∈ Ioo (0 : ℝ) 1, ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ R : ℝ, 0 < R → Rates.D C n h R ≤ M * Real.exp (-c * R^2) := by
  have h : alphaZero ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) Conventional.threshold_decimal.1,
     lt_trans Conventional.threshold_decimal.2 (by norm_num)⟩
  exact ⟨h,Critical.exponential C n h rfl⟩

theorem half : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num

-- The rates use k = n+2. Test all three unrestricted regimes at α = 1/2.
def bounds (n : ℕ) (lo hi : ℝ → ℝ) : Prop :=
  ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
    c * lo R ≤ Rates.G C n half R ∧ Rates.G C n half R ≤ M * hi R

private theorem at_half (n : ℕ) :
    bounds n (Favor.lowerRate n) (Favor.upperRate n) := by
  have ht : alphaZero < (1/2 : ℝ) := lt_trans Conventional.threshold_decimal.2 (by norm_num)
  obtain ⟨_,_,_,_,M,hM,h⟩ := Favor.theorem_three_ii n half ht
  obtain ⟨c,hc,h'⟩ := h 1 one_ne_zero
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [h'] with R hr C
  exact ⟨(hr C).1.trans (hr C).2.1, (hr C).2.2⟩

/-- `thm:rates` (ii) at k = 2, 3, 4, with both logarithmic gaps explicit. -/
theorem dimension_changes :
    bounds 0 (fun R => 1/R^3) (fun R => Real.sqrt (Real.log R)/R^3) ∧
    bounds 1 (fun R => 1/(R^2 * Real.log R))
      (fun R => Real.log (Real.log R)/(R^2 * Real.log R)) ∧
    bounds 2 (fun R => 1/R^2) (fun R => 1/R^2) :=
  ⟨at_half 0, at_half 1, at_half 2⟩

#print axioms full
#print axioms five
#print axioms positive
#print axioms one_instrument
#print axioms two_instruments
#print axioms size_and_dominance
#print axioms rates_at_five
#print axioms at_threshold
#print axioms half
#print axioms at_half
#print axioms dimension_changes

end CheckCLRT

