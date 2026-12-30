module

public import CLRT.UpperStripMoment
public import CLRT.AnalyticAverage
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian envelopes for analytic integration

The Gaussian moment up to the open threshold remains integrable
when multiplied by any polynomial in total squared length.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.ABC

variable {k : ℕ}

/-- `eq:ABC`. The two-column exponential moment is a product of central moments. -/
theorem exp_cols_integrable {a : ℝ} (ha : a < 1) :
    Integrable (fun p : Columns k => Real.exp (a*(colSq p.1+colSq p.2)/2)) (columnsLaw 0 0) := by
  have hi := Upper.central_integrable k ha
  refine (hi.mul_prod hi).congr (ae_of_all _ fun p => ?_)
  simp only [← Real.exp_add, mul_add, add_div]

private theorem poly_exp_bound {a b x : ℝ} (hab : a < b) (hx : 0 ≤ x) (m : ℕ) :
    (1+x)^m * Real.exp (a*x/2) ≤
      (Real.exp ((b-a)/2) * (m.factorial / ((b-a)/2)^m)) * Real.exp (b*x/2) := by
  let t := (b-a)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hab)
  have he := Real.pow_div_factorial_le_exp (t*(1+x)) (by positivity) m
  have h₁ := (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp he
  rw [mul_pow, mul_comm (t^m)] at h₁
  have h₂ := (le_div_iff₀ (pow_pos ht m)).mpr h₁
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  change _ = (Real.exp t * (m.factorial / t^m)) * Real.exp (b*x/2)
  rw [show Real.exp (t*(1+x)) * m.factorial / t^m * Real.exp (a*x/2) =
    Real.exp (t*(1+x)) * Real.exp (a*x/2) * (m.factorial/t^m) by ring,
    ← Real.exp_add, show t*(1+x)+a*x/2 = t+b*x/2 by unfold t; ring, Real.exp_add]
  ring

/-- `eq:ABC`. A polynomial factor can be absorbed by taking a slightly larger exponent. -/
theorem poly_exp_cols_integrable {a : ℝ} (ha : a < 1) (m : ℕ) :
    Integrable (fun p : Columns k => (1+colSq p.1+colSq p.2)^m *
      Real.exp (a*(colSq p.1+colSq p.2)/2)) (columnsLaw 0 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  refine ((exp_cols_integrable (k := k) hb').const_mul
    (Real.exp ((b-a)/2) * (m.factorial / ((b-a)/2)^m))).mono'
    (by unfold colSq; fun_prop) (ae_of_all _ fun p => ?_)
  have hx : 0 ≤ colSq p.1+colSq p.2 := by unfold colSq; positivity
  rw [add_assoc (1:ℝ), Real.norm_of_nonneg (by positivity)]
  exact poly_exp_bound hb hx m

/-- Squared projection in `eq:boundary`, zero when the second column vanishes. -/
def yStat (p : Columns k) := colDot p.1 p.2 ^ 2 / colSq p.2

/-- Residual squared length in `eq:boundary`. -/
def dStat (p : Columns k) := colSq p.1 - yStat p

theorem yStat_nonneg (p : Columns k) : 0 ≤ yStat p := by
  unfold yStat colSq
  positivity

theorem dStat_nonneg (p : Columns k) : 0 ≤ dStat p := by
  unfold dStat yStat
  have h : 0 ≤ colSq p.2 := by unfold colSq; positivity
  rcases h.eq_or_lt with he | hp
  · rw [← he, div_zero,sub_zero]
    unfold colSq
    positivity
  rw [← projection_sq _ _ hp]
  unfold colSq
  positivity

theorem yStat_measurable : Measurable (yStat (k := k)) := by
  unfold yStat colSq colDot
  fun_prop

theorem dStat_measurable : Measurable (dStat (k := k)) := by
  exact Measurable.sub (by unfold colSq; fun_prop) yStat_measurable

theorem reject_norm (ψ φ : Test (Columns k)) (p : Columns k) :
    ‖(↑(ψ.reject p - φ.reject p):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(ψ.bounds p).1,(ψ.bounds p).2,(φ.bounds p).1,(φ.bounds p).2]

theorem energy (p : Columns k) :
    colSq p.2 + yStat p + dStat p = colSq p.1 + colSq p.2 := by
  unfold dStat
  ring

private theorem triple_measurable :
    Measurable (fun p : Columns k => (colSq p.2, yStat p, dStat p)) :=
  Measurable.prodMk (by unfold colSq; fun_prop) (yStat_measurable.prodMk dStat_measurable)

private theorem weighted_measurable (ψ φ : Test (Columns k)) {f : ℝ → ℝ → ℝ → ℂ}
    (hm : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)) :
    Measurable (fun p => (↑(ψ.reject p - φ.reject p):ℂ) * f (colSq p.2) (yStat p) (dStat p)) :=
  (Complex.measurable_ofReal.comp (ψ.measurable.sub φ.measurable)).mul (hm.comp triple_measurable)

private theorem weighted_bound (ψ φ : Test (Columns k)) {f : ℝ → ℝ → ℝ → ℂ}
    {H a : ℝ} {m : ℕ} (hb : ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d →
      ‖f q y d‖ ≤ H * (1+(q+y+d))^m * Real.exp (a*(q+y+d)/2)) (p : Columns k) :
    ‖(↑(ψ.reject p - φ.reject p):ℂ) * f (colSq p.2) (yStat p) (dStat p)‖ ≤
      H*((1+colSq p.1+colSq p.2)^m * Real.exp (a*(colSq p.1+colSq p.2)/2)) := by
  rw [norm_mul]
  have hf := hb _ _ _ (show 0 ≤ colSq p.2 by unfold colSq; positivity)
    (yStat_nonneg p) (dStat_nonneg p)
  rw [energy, ← add_assoc, mul_assoc H] at hf
  exact (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans hf

/-- `eq:ABC`. At any real or complex parameter where the envelope holds,
the signed integral is absolutely convergent. -/
theorem weighted_integrable (ψ φ : Test (Columns k)) {f : ℝ → ℝ → ℝ → ℂ}
    {H a : ℝ} (ha : a < 1) (m : ℕ)
    (hm : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hb : ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d →
      ‖f q y d‖ ≤ H * (1+(q+y+d))^m * Real.exp (a*(q+y+d)/2)) :
    Integrable (fun p => (↑(ψ.reject p - φ.reject p):ℂ) * f (colSq p.2) (yStat p) (dStat p))
      (columnsLaw 0 0) :=
  ((poly_exp_cols_integrable ha m).const_mul H).mono'
    (weighted_measurable ψ φ hm).aestronglyMeasurable (ae_of_all _ (weighted_bound ψ φ hb))

/-- `eq:ABC`. Analytic integration allows a polynomial factor and only
requires measurability in the three statistics on the parameter domain. -/
theorem analytic_cols_poly (ψ φ : Test (Columns k)) {V : Set ℂ} (hV : IsOpen V)
    {F : ℂ → ℝ → ℝ → ℝ → ℂ} {H a : ℝ} (ha : a < 1) (m : ℕ)
    (hm : ∀ z ∈ V, Measurable (fun p : ℝ × ℝ × ℝ => F z p.1 p.2.1 p.2.2))
    (hf : ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d → AnalyticOnNhd ℂ (fun z => F z q y d) V)
    (hb : ∀ z ∈ V, ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d →
      ‖F z q y d‖ ≤ H * (1+(q+y+d))^m * Real.exp (a*(q+y+d)/2)) :
    AnalyticOnNhd ℂ (fun z => ∫ p, (↑(ψ.reject p - φ.reject p):ℂ) *
      F z (colSq p.2) (yStat p) (dStat p) ∂columnsLaw 0 0) V := by
  classical
  let G (z : ℂ) (p : Columns k) := (↑(ψ.reject p - φ.reject p):ℂ) *
    F z (colSq p.2) (yStat p) (dStat p)
  let J (z : ℂ) : Columns k → ℂ := if z ∈ V then G z else 0
  have hJ (z : ℂ) (hz : z ∈ V) : J z = G z := ite_eq_left hz
  refine AnalyticOnNhd.congr hV
    (analytic_integral_on (μ := columnsLaw (k := k) 0 0) (F := J) hV ?_ ?_ ?_) ?_
  · intro z
    by_cases hz : z ∈ V
    · rw [hJ z hz]
      exact (weighted_measurable ψ φ (hm z hz)).aestronglyMeasurable
    · rw [show J z = 0 from ite_eq_right hz]
      exact aestronglyMeasurable_const
  · intro p
    have h := hf _ _ _ (show 0 ≤ colSq p.2 by unfold colSq; positivity)
      (yStat_nonneg p) (dStat_nonneg p)
    exact (h.differentiableOn.const_mul (↑(ψ.reject p - φ.reject p):ℂ)).congr
      (fun z hz => congrFun (hJ z hz) p)
  · intro x hx
    refine ⟨_,(poly_exp_cols_integrable ha m).const_mul H,V,hV.mem_nhds hx,
      ae_of_all _ fun p z hz => ?_⟩
    rw [hJ z hz]
    exact weighted_bound ψ φ (hb z hz) p
  · intro z hz
    simp only [hJ z hz, G]

/-- `eq:ABC`. Continuous statistical kernels with a common strictly
subcritical Gaussian bound give a holomorphic signed expectation. -/
theorem analytic_cols (ψ φ : Test (Columns k)) {V : Set ℂ} (hV : IsOpen V)
    {F : ℂ → ℝ → ℝ → ℝ → ℂ} {H a : ℝ} (ha : a < 1)
    (hc : ∀ z ∈ V, Continuous (fun p : ℝ × ℝ × ℝ => F z p.1 p.2.1 p.2.2))
    (hf : ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d → AnalyticOnNhd ℂ (fun z => F z q y d) V)
    (hb : ∀ z ∈ V, ∀ q y d : ℝ, 0 ≤ q → 0 ≤ y → 0 ≤ d →
      ‖F z q y d‖ ≤ H * Real.exp (a*(q+y+d)/2)) :
    AnalyticOnNhd ℂ (fun z => ∫ p, (↑(ψ.reject p - φ.reject p):ℂ) *
      F z (colSq p.2) (yStat p) (dStat p) ∂columnsLaw 0 0) V := by
  refine analytic_cols_poly ψ φ hV (H := H) ha 0 (fun z hz => (hc z hz).measurable) hf ?_
  simpa only [pow_zero, mul_one] using hb

end CLRT.ABC
