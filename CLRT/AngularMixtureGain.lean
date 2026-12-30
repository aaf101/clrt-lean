module

public import CLRT.RateClasses

/-! The sign average in `sec:logproof`, prior to integrating over the vector of means. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture

variable {k : ℕ}

def Q (V : Fin k → ℝ) : ℝ := colSq V / 2

def L (V : Fin k → ℝ) (v : ℝ) (p : Columns k) : ℝ :=
  Real.exp (-Q V + Real.sqrt (1-v) * colDot V p.2) *
    Real.cosh (Real.sqrt v * colDot V p.1)

def signedGain (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (v : ℝ) : ℝ :=
  (Rates.gain (columnsLaw (Real.sqrt v • V) (Real.sqrt (1-v) • V)) ψ φ +
   Rates.gain (columnsLaw ((-Real.sqrt v) • V) (Real.sqrt (1-v) • V)) ψ φ) / 2

theorem signedGain_nonneg {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (hw : Rates.feasible C n hα ψ)
    (V : Fin (n+2) → ℝ) (v : ℝ) :
    0 ≤ signedGain ψ (asTest (knownRule n hα) (n+2)) V v :=
  div_nonneg (add_nonneg
    (sub_nonneg.mpr (Oracle.all_shifts C (known_clrt_condSimilar n hα) hw V _ _))
    (sub_nonneg.mpr (Oracle.all_shifts C (known_clrt_condSimilar n hα) hw V _ _))) (by norm_num)

theorem L_pos (V : Fin k → ℝ) (v : ℝ) (p : Columns k) : 0 < L V v p :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

private theorem dot_smul (V S : Fin k → ℝ) (a : ℝ) :
    colDot (a • V) S = a * colDot V S := by
  simp only [colDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem L_eq (V : Fin k → ℝ) (v : ℝ) (p : Columns k) :
    L V v p = Real.exp (-Q V) *
      (expPair (Real.sqrt v • V) (Real.sqrt (1-v) • V) p +
       expPair ((-Real.sqrt v) • V) (Real.sqrt (1-v) • V) p) / 2 := by
  simp only [L,Real.cosh_eq,expPair,dot_smul,neg_mul,Real.exp_add]
  ring

theorem L_integrable (V : Fin k → ℝ) (v : ℝ) : Integrable (L V v) (columnsLaw 0 0) := by
  rw [show L V v = _ from funext (L_eq V v)]
  exact (((pair_integrable _ _).add (pair_integrable _ _)).const_mul _).div_const _

theorem signedGain_integrable (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (v : ℝ) :
    Integrable (fun p => (ψ.reject p - φ.reject p) * L V v p) (columnsLaw 0 0) := by
  simp_rw [sub_mul]
  exact (ψ.mul_integrable (L_integrable V v)).sub (φ.mul_integrable (L_integrable V v))

/-- `sec:logproof`. Equal weights on opposite shifts of S, at the same mean of T. -/
theorem signedPower_eq (ψ : Test (Columns k)) (V : Fin k → ℝ)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ((∫ p, ψ.reject p ∂columnsLaw (Real.sqrt v • V) (Real.sqrt (1-v) • V)) +
     (∫ p, ψ.reject p ∂columnsLaw ((-Real.sqrt v) • V) (Real.sqrt (1-v) • V))) / 2 =
    ∫ p, ψ.reject p * L V v p ∂columnsLaw 0 0 := by
  have hsq : v * colSq V + (1-v) * colSq V = colSq V := by ring
  rw [pair_tilt,pair_tilt]
  simp only [colSq_smul,neg_sq,Real.sq_sqrt hv.1,Real.sq_sqrt (sub_nonneg.mpr hv.2),hsq]
  rw [← mul_add,← integral_add (ψ.mul_integrable (pair_integrable _ _))
    (ψ.mul_integrable (pair_integrable _ _)),← integral_const_mul, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun p => by simp only [L_eq,Q]; ring)

/-- `sec:logproof`. The sign-averaged gain expressed under the central law. -/
theorem signedGain_eq (ψ φ : Test (Columns k)) (V : Fin k → ℝ)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    signedGain ψ φ V v =
      ∫ p, (ψ.reject p - φ.reject p) * L V v p ∂columnsLaw 0 0 := by
  simp_rw [sub_mul]
  rw [integral_sub (ψ.mul_integrable (L_integrable V v)) (φ.mul_integrable (L_integrable V v)),
    ← signedPower_eq _ _ hv, ← signedPower_eq _ _ hv]
  unfold signedGain Rates.gain
  ring

end CLRT.AngularMixture
