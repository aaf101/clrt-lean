module

public import CLRT.SlopeReserveWindowRule
public import CLRT.LaplaceBeta
public import CLRT.LaplaceChi
public import CLRT.SphereEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform residual mass and spherical moment lower estimates in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open SlopeWindow Conditional
variable {x y d a b c C B r t z α H L E δ η ℓ l M R Q : ℝ} {n k : ℕ} {u : Fin (n+2) → ℝ}

open ProbabilityTheory Laplace

private theorem gamma_lower (hc : 0 < c) (hr : 1 ≤ r) (hx : x ∈ band r) :
    (1/2:ℝ)^c / Gamma c * exp (-1/2-r/2) / (1+r) ≤ gammaPDFReal c (1/2) x := by
  have hx' := hr.trans hx.1
  have hp := zero_lt_one.trans_le hx'
  have hg := Gamma_pos_of_pos hc
  have ho : 1/(1+r) ≤ x^(c-1) := by
    refine (one_div_le_one_div_of_le hp (show x ≤ 1+r by linarith [hx.2])).trans ?_
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hx' (by linarith)
  rw [gammaPDFReal,ite_eq_left hp.le,mul_assoc]
  calc
    _ = (1/2:ℝ)^c / Gamma c * (1/(1+r) * exp (-1/2-r/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul ho (exp_le_exp.mpr (by linarith [hx.2]))
        (exp_pos _).le (by positivity)) (by positivity)


/-- Central chi-square mass of a whole unit window in `sec:angular`,
with a uniform polynomial price valid also at one degree of freedom. -/
theorem band_lower (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ≥ (1:ℝ), c * exp (-r/2)/(1+r) ≤
      (chiSqLaw (n+1)).real (band r) := by
  let p := ((n:ℝ)+1)/2
  have hp : 0 < p := by unfold p;positivity
  have hg := Gamma_pos_of_pos hp
  let C := (1/2:ℝ)^p / Gamma p
  refine ⟨C*exp (-1/2),by unfold C;positivity,?_⟩
  intro r hr
  have hm : MeasurableSet (band r) := band_meas _
  have h₁ : (chiSqLaw (n+1)).real (band r) = ∫ y in band r, gammaPDFReal p (1/2) y := by
    rw [chi_gamma,← integral_indicator_one hm,
      gamma_expectation hp (by norm_num),← integral_indicator hm]
    exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ band r <;> simp [hy])
  have hi := (gamma_integrable hp (show (0:ℝ) < 1/2 by norm_num)).integrableOn (s:=band r)
  have h₂ := setIntegral_mono_on (f:=fun _ => C*exp (-1/2-r/2)/(1+r))
    (integrableOn_const (by unfold band;finiteness)) hi hm (fun _ hx => gamma_lower hp hr hx)
  rw [setIntegral_const,smul_eq_mul,band,Real.volume_real_Icc,show r+1-r=1 by ring,
    max_eq_left zero_le_one,one_mul,sub_eq_add_neg,exp_add] at h₂
  rw [h₁]
  simpa only [neg_div,mul_assoc,band] using h₂


private theorem sphere_lower (j : Fin k) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ≥ (0:ℝ), c*exp r/(1+r)^k ≤ sphereF j (r^2) := by
  let C := (2 : ℝ) ^ (((k : ℝ) - 3) / 2) * Gamma (k / 2) / √Real.pi
  have hk : 0 < k := Fin.pos j
  have hg : 0 < Gamma ((k:ℝ)/2) := Gamma_pos_of_pos (by positivity)
  have hc : 0 < C := by unfold C;positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp (((SphereEquivalent.normalized_limit j).eventually
    (lt_mem_nhds (show C/2 < C by linarith))).and (eventually_ge_atTop (1:ℝ)))
  have hz := sphereF_pos j (le_refl (0:ℝ))
  refine ⟨min (C/2) (sphereF j 0/exp R),by positivity,?_⟩
  intro r hr
  have he : 1 ≤ (1+r)^k := one_le_pow₀ (by linarith)
  have hp := sphereF_pos j (sq_nonneg r)
  rw [div_le_iff₀ (by positivity)]
  rcases le_total r R with h|h
  · refine (mul_le_mul (min_le_right _ _) (exp_le_exp.mpr h)
      (exp_pos _).le (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ (exp_pos _).ne']
    exact (sphereF_monotone j (sq_nonneg r)).trans (le_mul_of_one_le_right hp.le he)
  obtain ⟨hu,hr'⟩ := hR r h
  have hd : r^(((k:ℝ)-1)/2) ≤ (1+r)^k := by
    refine le_trans (rpow_le_rpow_of_exponent_le hr'
      (show ((k:ℝ)-1)/2 ≤ k by linarith [Nat.cast_nonneg (α:=ℝ) k])) ?_
    rw [rpow_natCast];gcongr;linarith
  have hh := mul_le_mul_of_nonneg_right ((min_le_left (C/2)
      (sphereF j 0/exp R)).trans hu.le) (exp_pos r).le
  refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd hp.le))
  rw [exp_neg];field_simp


def radius (ℓ a b : ℝ) := √(b^2 + ℓ^2*a^2)

theorem radius_mem (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    radius ℓ a b ∈ Icc b (b+ℓ*a) := by
  refine ⟨le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)),sqrt_le_iff.mpr
    ⟨by positivity,?_⟩⟩
  linarith only [mul_nonneg hb (mul_nonneg hℓ ha)]


/-- Lower estimate for the plus term in the slope derivative on
`sec:angular`'s moving interval. -/
theorem kd_lower (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ℓ t a b : ℝ}, 0 ≤ t → 0 ≤ a → 0 ≤ b →
      ∀ d ∈ band (start ℓ t), ∀ y : ℝ,
      c * a^2 * exp (t * radius ℓ a b) / (1+t*radius ℓ a b)^(n+4) ≤
        Reserve.kd n a (b*t) y d := by
  let j : Fin (n+4) := 0
  obtain ⟨c,hc,hc'⟩ := sphere_lower j
  let V := 4*((n:ℝ)+2)
  have hv : 0 < V := by unfold V;positivity
  refine ⟨c/V,by positivity,?_⟩
  intro ℓ t a b ht ha hb d hd y
  have hp := (d_offset hd).1
  have hd' := (show 0 ≤ ℓ^2*t^2 by positivity).trans hp
  have hu : (t*radius ℓ a b)^2 ≤ (b*t + a*√y)^2 + a^2*d := by
    rw [radius,mul_pow,sq_sqrt (by positivity)]
    have hf : (b*t)^2 ≤ (b*t+a*√y)^2 := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith only [hf,mul_le_mul_of_nonneg_left hp (sq_nonneg a)]
  have hn := sphereF_pos j (show 0 ≤ (b*t-a*√y)^2+a^2*d by positivity)
  have hr : 0 ≤ radius ℓ a b := sqrt_nonneg _
  have he := (hc' (t * radius ℓ a b) (by positivity)).trans
    ((sphereF_monotone j hu).trans (le_add_of_nonneg_right hn.le))
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg a)) hv.le)
  ring

end CLRT.ExactFavor
