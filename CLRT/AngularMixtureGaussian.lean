module

public import CLRT.AngularMixtureGain
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Gaussian integration of the two signs in `sec:logproof`, with Lebesgue measure
on the full space of mean vectors. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture

variable {k : ℕ}

def weightC (l : ℂ) (V : Fin k → ℝ) : ℂ :=
  (2 * Real.pi * l) ^ (-((k:ℂ)/2)) * Complex.exp ((1 - 1/l) * Q V)

def mixC (l : ℂ) (v : ℝ) (p : Columns k) : ℂ :=
  (Complex.exp (l * colSq (fitColumn p.1 p.2 (Real.sqrt v) (Real.sqrt (1-v))) / 2) +
   Complex.exp (l * colSq (fitColumn p.1 p.2 (-Real.sqrt v) (Real.sqrt (1-v))) / 2)) / 2

def weight (l : ℝ) (V : Fin k → ℝ) : ℝ :=
  (2 * Real.pi * l) ^ (-((k:ℝ)/2)) * Real.exp ((1 - 1/l) * Q V)

def mix (l v : ℝ) (p : Columns k) : ℝ :=
  (Real.exp (l * colSq (fitColumn p.1 p.2 (Real.sqrt v) (Real.sqrt (1-v))) / 2) +
   Real.exp (l * colSq (fitColumn p.1 p.2 (-Real.sqrt v) (Real.sqrt (1-v))) / 2)) / 2

private def gaussian (l : ℂ) (w V : Fin k → ℝ) : ℂ :=
  (2 * Real.pi * l) ^ (-((k:ℂ)/2)) *
    Complex.exp (-(2*l)⁻¹ * ∑ i, (V i : ℂ) ^ 2 + ∑ i, (w i : ℂ) * V i)

private theorem inv_pos {l : ℂ} (hl : 0 < l.re) : 0 < ((2*l)⁻¹).re := by
  have h : 0 < (2*l).re := by simpa [Complex.mul_re] using hl
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (fun he => (by simp [he] at h)))

private theorem gaussian_integrable {l : ℂ} (hl : 0 < l.re) (w : Fin k → ℝ) :
    Integrable (gaussian l w) :=
  (GaussianFourier.integrable_cexp_neg_mul_sum_add (inv_pos hl)
    (fun i => (w i : ℂ))).const_mul _

private theorem gaussian_integral {l : ℂ} (hl : 0 < l.re) (w : Fin k → ℝ) :
    (∫ V, gaussian l w V) = Complex.exp (l * colSq w / 2) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hn : l ≠ 0 := fun he => by simp [he] at hl
  have ha : (2 * Real.pi * l) ^ ((k:ℂ)/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (mul_ne_zero two_ne_zero hp) hn))
  unfold gaussian
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add (inv_pos hl)
    (fun i => (w i : ℂ)), Fintype.card_fin, div_inv_eq_mul,
    show (Real.pi:ℂ) * (2*l) = 2 * Real.pi * l by ring, Complex.cpow_neg, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul]
  congr 1
  simp only [colSq, Complex.ofReal_sum, Complex.ofReal_pow]
  field_simp
  ring

private theorem scalar_dot (V S T : Fin k → ℝ) (a b : ℝ) :
    colDot (fitColumn S T a b) V = a * colDot V S + b * colDot V T := by
  simp only [colDot,fitColumn,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem weight_exp (l : ℂ) (V S T : Fin k → ℝ) (a b : ℝ) :
    weightC l V * Complex.exp (-((Q V:ℝ):ℂ) + b * (colDot V T:ℂ)) *
      Complex.exp (a * (colDot V S:ℂ)) =
      gaussian l (fitColumn S T a b) V := by
  have hs : (colSq V : ℂ) = ∑ i, (V i : ℂ)^2 := by simp [colSq]
  have hd : (colDot (fitColumn S T a b) V : ℂ) =
      ∑ i, (fitColumn S T a b i : ℂ) * V i := by simp [colDot]
  rw [weightC,gaussian,← hs,← hd,scalar_dot,mul_assoc,mul_assoc,← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  simp only [Q,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,mul_inv,one_div]
  ring

private theorem split (l : ℂ) (v : ℝ) (p : Columns k) (V : Fin k → ℝ) :
    weightC l V * L V v p =
    (gaussian l (fitColumn p.1 p.2 (Real.sqrt v) (Real.sqrt (1-v))) V +
     gaussian l (fitColumn p.1 p.2 (-Real.sqrt v) (Real.sqrt (1-v))) V) / 2 := by
  rw [← weight_exp,← weight_exp,L,Real.cosh_eq]
  push_cast
  rw [neg_mul]
  ring

/-- `sec:logproof`. The complex-weighted likelihood is absolutely integrable for each
data pair, including when the weight alone has infinite mass. -/
theorem weightC_integrable {l : ℂ} (hl : 0 < l.re) (v : ℝ) (p : Columns k) :
    Integrable (fun V => weightC l V * L V v p) := by
  simp_rw [split]
  exact ((gaussian_integrable hl _).add (gaussian_integrable hl _)).div_const _

/-- `sec:logproof`. The Gaussian integral formula on the whole right half-plane. -/
theorem weightC_integral {l : ℂ} (hl : 0 < l.re) (v : ℝ) (p : Columns k) :
    (∫ V, weightC l V * L V v p) = mixC l v p := by
  simp_rw [split]
  rw [integral_div, integral_add (gaussian_integrable hl _) (gaussian_integrable hl _),
    gaussian_integral hl, gaussian_integral hl]
  rfl

theorem weight_pos {l : ℝ} (hl : 0 < l) (V : Fin k → ℝ) : 0 < weight l V := by
  unfold weight
  positivity

theorem weight_ofReal {l : ℝ} (hl : 0 < l) (V : Fin k → ℝ) :
    (weight l V : ℂ) = weightC l V := by
  rw [weight,weightC,Complex.ofReal_mul,Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem mix_ofReal (l v : ℝ) (p : Columns k) : (mix l v p : ℂ) = mixC l v p := by
  unfold mix mixC
  push_cast
  rfl

/-- `sec:logproof`. Absolute integrability with the real mixing weight. -/
theorem weight_integrable {l : ℝ} (hl : 0 < l) (v : ℝ) (p : Columns k) :
    Integrable (fun V => weight l V * L V v p) := by
  have h := (weightC_integrable (l := (l:ℂ)) hl v p).re
  simp only [← weight_ofReal hl, ← Complex.ofReal_mul,RCLike.re_to_complex,
    Complex.ofReal_re] at h
  exact h

/-- `sec:logproof`. The normalized Lebesgue mixture at every positive real scale. -/
theorem weight_integral {l : ℝ} (hl : 0 < l) (v : ℝ) (p : Columns k) :
    (∫ V, weight l V * L V v p) = mix l v p := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,mix_ofReal]
  simp_rw [Complex.ofReal_mul,weight_ofReal hl]
  exact weightC_integral hl v p

end CLRT.AngularMixture
