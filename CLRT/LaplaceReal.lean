module

public import CLRT.LaplaceBeta
public import CLRT.LaplaceChi

/-! Real Laplace representation and truncation for Lemma `lem:cal`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
namespace CLRT.Laplace

/-- The real kernel in Lemma `lem:cal`, taking the integer m = n+1
and hence p = m-p = (n+1)/2. -/
def realH (n : ℕ) (c r : ℝ) : ℝ :=
  let p := ((n:ℝ)+1)/2
  r^n / (Real.Gamma p * Real.Gamma p) *
    ∫ u in Ioo (0:ℝ) 1, u^(p-1) * (1-u)^(p-1) * (chiSqLaw 1).real (Iic (c*(1-r*u)))

private theorem chi_bound (x : ℝ) : (chiSqLaw 1).real (Iic x) ≤ 1 := by
  simp

/-- Lemma `lem:cal`. The beta–gamma decomposition gives the exact
conditional acceptance probability at a trial cutoff. -/
theorem realH_acceptance (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    Calibration.M (chiCalibration n) c (2*x) =
      x^(n+1) * ∫ r in Ioi (0:ℝ), Real.exp (-x*r) * realH n c r := by
  let p := ((n:ℝ)+1)/2
  have hp : 0 < p := by unfold p; positivity
  let f (u : ℝ) := (chiCalibration n).F (c*(1-u))
  have hf : Measurable f := (chiCalibration n).continuous.measurable.comp
    (show Measurable (fun u : ℝ => c*(1-u)) by fun_prop)
  have hb (u : ℝ) : |f u| ≤ 1 := by
    change |(chiSqLaw 1).real (Iic _)| ≤ 1
    rw [abs_of_nonneg measureReal_nonneg]
    exact chi_bound _
  change (∫ y, f (y/(2*x)) ∂chiSqLaw (n+1)) = _
  rw [← integral_map (show Measurable (fun y : ℝ => y/(2*x)) by fun_prop).aemeasurable
    hf.aestronglyMeasurable, chi_scaled_gamma n hx, gamma_beta hp hp hx hf hb]
  have he : p+p = ((n+1:ℕ):ℝ) := by unfold p; push_cast; ring
  have he' : p+p-1 = (n:ℝ) := by unfold p; ring
  simp only [he', Real.rpow_natCast]
  rw [he, Real.rpow_natCast]
  rfl

/-- The probability factor is between zero and one, leaving a
polynomial upper bound with the exact beta normalization. -/
theorem realH_bounds (n : ℕ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    realH n c r ∈ Icc (0:ℝ) (r^n / (n.factorial:ℝ)) := by
  let p := ((n:ℝ)+1)/2
  have hp : 0 < p := by unfold p; positivity
  let w (u : ℝ) := u^(p-1)*(1-u)^(p-1)
  let f (u : ℝ) := (chiSqLaw 1).real (Iic (c*(1-r*u)))
  have hw : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] w :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun u => w u * f u :=
    hw.mono fun _ hu => mul_nonneg hu measureReal_nonneg
  have hb : (∫ u in Ioo (0:ℝ) 1, w u * f u) ≤ ∫ u in Ioo (0:ℝ) 1, w u :=
    integral_mono_of_nonneg h₀ (beta_integrable hp hp)
      (hw.mono fun _ hu => mul_le_of_le_one_right hu (chi_bound _))
  have hΓ := Real.Gamma_pos_of_pos hp
  have hc : 0 ≤ r^n / (Real.Gamma p * Real.Gamma p) := by positivity
  refine ⟨mul_nonneg hc (integral_nonneg_of_ae h₀), (mul_le_mul_of_nonneg_left hb hc).trans_eq ?_⟩
  unfold w
  rw [beta_mass hp hp, show p+p = (n:ℝ)+1 by unfold p; ring, Real.Gamma_nat_eq_factorial]
  field_simp

theorem realH_measurable (n : ℕ) (c : ℝ) : Measurable (realH n c) := by
  let p := ((n:ℝ)+1)/2
  let f (r u : ℝ) := u^(p-1) * (1-u)^(p-1) * (chiCalibration n).F (c*(1-r*u))
  have hf : Measurable (Function.uncurry f) := by
    have h := (chiCalibration n).continuous.measurable
    unfold Function.uncurry f
    fun_prop
  exact (show Measurable (fun r : ℝ => r^n / (Real.Gamma p * Real.Gamma p)) by fun_prop).mul
    ((hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo 0 1))).measurable)

private theorem gamma_majorant (n : ℕ) (c : ℝ) {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) :
    Real.exp (-x*r) * realH n c r ≤
      (x^((n:ℝ)+1))⁻¹ * gammaPDFReal ((n:ℝ)+1) x r := by
  refine (mul_le_mul_of_nonneg_left (realH_bounds n c hr).2 (Real.exp_pos _).le).trans_eq ?_
  rw [gammaPDFReal, ite_eq_left hr, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Real.rpow_natCast, neg_mul]
  field_simp

/-- The real Laplace integral in Lemma `lem:cal` is absolutely convergent
at every strictly positive rate. -/
theorem realH_integrable (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => Real.exp (-x*r) * realH n c r) (Ioi 0) := by
  have hi := gamma_integrable (show 0 < (n:ℝ)+1 by positivity) hx
  have hm := realH_measurable n c
  refine ((hi.const_mul (x^((n:ℝ)+1))⁻¹).integrableOn).mono' (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (realH_bounds n c hr.le).1)]
  exact gamma_majorant n c hx hr.le

private theorem tail_bound (n : ℕ) {c t D r : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) (hD : 0 < D)
    (hr : D < r) :
    Real.exp (-(t+c/2)*r) * realH n c r ≤
      (Real.exp D * Real.exp (-D*t)) * gammaPDFReal ((n:ℝ)+1) 1 r := by
  have hr' : 0 ≤ r := (hD.trans hr).le
  have hg := gamma_majorant n c zero_lt_one hr'
  rw [Real.one_rpow, inv_one, one_mul] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (realH_bounds n c hr').1
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hr.le), mul_nonneg hc hr']

/-- Lemma `lem:cal`. Reserving one unit of the rate for integrability
bounds the omitted tail uniformly over all nonnegative cutoffs. -/
theorem realH_tail (n : ℕ) {c t D : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) (hD : 0 < D) :
    |∫ r in Ioi D, Real.exp (-(t+c/2)*r) * realH n c r| ≤ Real.exp D * Real.exp (-D*t) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hi := (gamma_integrable hp zero_lt_one).const_mul (Real.exp D * Real.exp (-D*t))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi D)] fun r => Real.exp (-(t+c/2)*r) * realH n c r :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.exp_pos _).le (realH_bounds n c (hD.trans hr).le).1
  rw [abs_of_nonneg (integral_nonneg_of_ae hn)]
  refine (integral_mono_of_nonneg hn hi.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr => tail_bound n hc ht hD hr)).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun r =>
    mul_nonneg (by positivity) (gammaPDFReal_nonneg hp zero_lt_one r))).trans_eq ?_
  rw [integral_const_mul, gamma_mass hp zero_lt_one, mul_one]

/-- Truncated acceptance formula before integration by parts, with the
factor x^(n+1) restored and the truncation error made explicit. -/
theorem realH_truncated (n : ℕ) {c t D : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) (hD : 0 < D) :
    |Calibration.M (chiCalibration n) c (2*t+c) -
      (t+c/2)^(n+1) * (∫ r in (0:ℝ)..D, Real.exp (-(t+c/2)*r) * realH n c r)| ≤
        (t+c/2)^(n+1) * (Real.exp D * Real.exp (-D*t)) := by
  have hx : 0 < t+c/2 := by linarith
  have hi := realH_integrable n c hx
  rw [show 2*t+c = 2*(t+c/2) by ring, realH_acceptance n c hx,
    intervalIntegral.integral_of_le hD.le, ← Ioc_union_Ioi_eq_Ioi hD.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hD.le)),
    ← mul_sub, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hx _)]
  exact mul_le_mul_of_nonneg_left (realH_tail n hc ht hD) (pow_nonneg hx.le _)

end CLRT.Laplace
