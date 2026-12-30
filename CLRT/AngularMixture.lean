module

public import CLRT.AngularMixtureBoundary

/-! Small angles for the sign-averaged gain in `sec:logproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture

variable {k : ℕ}

theorem L_integral (V : Fin k → ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ p, L V v p ∂columnsLaw 0 0) = 1 := by
  let ψ : Test (Columns k) := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa [ψ] using (signedPower_eq ψ V hv).symm

theorem signedGain_zero {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (hw : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ) :
    signedGain ψ (asTest (knownRule n hα) (n+2)) V 0 = 0 := by
  have hi : Rates.gain (columnsLaw 0 V) ψ (asTest (knownRule n hα) (n+2)) = 0 :=
    Rates.feasible_null hw V
  simp [signedGain,hi]

theorem L_minorant (V : Fin k → ℝ) {v : ℝ} (hv : v ≤ 1) (p : Columns k) :
    Real.exp (-(v * Q V)) * L (Real.sqrt (1-v) • V) 0 p ≤ L V v p := by
  have hd : colDot (Real.sqrt (1-v) • V) p.2 = Real.sqrt (1-v) * colDot V p.2 := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [L,hd,Q,colSq_smul,Real.sq_sqrt (sub_nonneg.mpr hv),sub_zero,Real.sqrt_one,
    one_mul,Real.sqrt_zero,zero_mul,Real.cosh_zero,mul_one,← Real.exp_add]
  rw [show -(v * (colSq V / 2)) + (-((1-v)*colSq V / 2) + Real.sqrt (1-v) * colDot V p.2) =
    -(colSq V / 2) + Real.sqrt (1-v) * colDot V p.2 by ring]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh _)

private theorem deficit_integral (ψ φ : Test (Columns k)) (V : Fin k → ℝ)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ p, L V v p - (ψ.reject p - φ.reject p) * L V v p ∂columnsLaw 0 0)
      = 1 - signedGain ψ φ V v := by
  rw [integral_sub (L_integrable V v) (signedGain_integrable ψ φ V v),
    L_integral V hv,signedGain_eq ψ φ V hv]

/-- `sec:logproof`. The pointwise minorant of the sign mixture yields a uniform
bound using equality of null powers at the shifted mean of T. -/
theorem signedGain_le {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (hw : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    signedGain ψ (asTest (knownRule n hα) (n+2)) V v ≤ min (v * Q V) 1 := by
  let W := Real.sqrt (1-v) • V
  let φ := asTest (knownRule n hα) (n+2)
  let a := Real.exp (-(v * Q V))
  have hi := integral_mono
    (((L_integrable W 0).sub (signedGain_integrable ψ φ W 0)).const_mul a)
    ((L_integrable V v).sub (signedGain_integrable ψ φ V v))
    (fun p => by
      have he : 0 ≤ 1 - (ψ.reject p - φ.reject p) := by
        linarith only [(ψ.bounds p).2,(φ.bounds p).1]
      have hm : a * L W 0 p ≤ L V v p := L_minorant V hv.2 p
      simpa only [Pi.sub_apply,sub_mul,one_mul,mul_left_comm (ψ.reject p - φ.reject p),
        mul_sub] using mul_le_mul_of_nonneg_left hm he)
  simp only [Pi.sub_apply,integral_const_mul,deficit_integral ψ φ V hv,
    deficit_integral ψ φ W (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),φ,
    signedGain_zero hw,sub_zero,mul_one,a] at hi
  exact le_min (by linarith only [hi, Real.add_one_le_exp (-(v * Q V))])
    (by linarith only [hi, Real.exp_pos (-(v * Q V))])

end CLRT.AngularMixture
