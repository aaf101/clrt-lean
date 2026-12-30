module

public import CLRT.ChartPoint
public import CLRT.OracleGain
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing radial coordinates after `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

variable {α B a : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
variable {m : ℝ → ℝ}

private theorem far {a b R F c : ℝ} (he : a^2+b^2 = R^2) (ha : b^2 ≤ a^2)
    (hR : 1 ≤ R) (hc : 0 < c) (hF : 0 < F) :
    F * Real.exp (-c*a^2) / R^2 ≤ (2*F/c)*(1/R^3) := by
  have hr := zero_lt_one.trans_le hR
  have hh : c * R ≤ 2 * Real.exp (c*a^2) := by
    have hg : R ≤ 2*a^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hg hc.le, Real.add_one_le_exp (c*a^2)]
  rw [neg_mul,Real.exp_neg]
  field_simp
  linarith

private theorem cone {K : ℝ} (h : ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X n hα ψ →
    ∀ a : ℝ, a^2 ≤ B^2 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      Rates.gain (columnsLaw (a • u) (B • u)) ψ (clrtLevel n hα).1 ≤ K * m B) :
    ∀ᶠ R : ℝ in atTop, ∀ X ψ, feasible X n hα ψ → ∀ a b : ℝ,
      a^2+b^2 = R^2 → a^2 ≤ b^2 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      Rates.gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ K * m |b| := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2*D)] with R hr X ψ hψ a b he ha u hu
  have hh : R ≤ 2*|b| := le_of_sq_le_sq (by rw [mul_pow,sq_abs]; nlinarith) (by positivity)
  have hg := hD |b| (by linarith) X ψ hψ
  rcases le_total 0 b with hb|hb
  · simpa [abs_of_nonneg hb] using hg a (by simpa using ha) u hu
  · have hv : colSq (-u) = 1 := by simpa [colSq] using hu
    simpa [abs_of_nonpos hb] using hg (-a) (by simpa using ha) (-u) hv


private theorem radial {m : ℝ → ℝ}
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ X ψ, feasible X n hα ψ →
      ∀ a : ℝ, a^2 ≤ B^2 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        Rates.gain (columnsLaw (a • u) (B • u)) ψ (clrtLevel n hα).1 ≤ K * m B)
    (hs : ∀ᶠ R : ℝ in atTop, 1/R^3 ≤ m R)
    (hc : ∀ᶠ R : ℝ in atTop, ∀ B ∈ Icc (R/2) R, m B ≤ 8*m R) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C n hα R ≤ M * m R := by
  obtain ⟨K,hK,hk⟩ := h
  obtain ⟨F,c,hF,hc',hf⟩ := Oracle.corollary_four_pointwise n hα
  refine ⟨max (8*K) (2*F/c),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs,hc,cone hk] with R hr hsr hcr hkr
  intro C
  have hR := zero_lt_one.trans_le hr
  have hm : 0 ≤ m R := (by positivity : 0 ≤ 1/R^3).trans hsr
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hψ,a,b,he,u,hu,rfl⟩
  rcases le_total (a^2) (b^2) with ha|ha
  · have hb : |b| ∈ Icc (R/2) R := by
      constructor
      · apply le_of_sq_le_sq _ (abs_nonneg _)
        rw [sq_abs]
        nlinarith
      · exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg a]) hR.le
    refine (hkr C ψ hψ a b he ha u hu).trans ?_
    refine (mul_le_mul_of_nonneg_left (hcr _ hb) hK.le).trans ?_
    rw [← mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hm
  · obtain ⟨_,hg,hd⟩ := hf C ψ hψ a b R u hu hr he.symm
    exact (hg.trans hd).trans ((far he ha hr hc' hF).trans
      (mul_le_mul (le_max_right _ _) hsr (by positivity) (by positivity)))

private theorem compare_two : ∀ᶠ R : ℝ in atTop, ∀ B ∈ Icc (R/2) R,
    Real.sqrt (Real.log B) / B^3 ≤ 8*(Real.sqrt (Real.log R) / R^3) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr B hb
  have hB := (half_pos hr).trans_le hb.1
  have h := pow_le_pow_left₀ hr.le (show R ≤ 2*B by linarith [hb.1]) 3
  have hl := Real.sqrt_le_sqrt (Real.log_le_log hB hb.2)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ R^3),
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (Real.log R))]


private theorem compare_three : ∀ᶠ R : ℝ in atTop, ∀ B ∈ Icc (R/2) R,
    Real.log (Real.log B) / (B^2*Real.log B) ≤
      8*(Real.log (Real.log R) / (R^2*Real.log R)) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with R hr hl B hb
  have hR : 0 < R := by linarith
  have hB : 1 < B := by linarith [hb.1]
  have hL := zero_lt_one.trans_le hl
  have hB' := Real.log_pos hB
  have h₁ := Real.log_le_log hR (show R ≤ B^2 by nlinarith [hb.1])
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ : R^2 ≤ 4*B^2 := by nlinarith [hb.1]
  have h₃ := Real.log_le_log hB' (Real.log_le_log (zero_lt_one.trans hB) hb.2)
  have h₄ := mul_le_mul h₂ h₁ hL.le (by positivity)
  have h₅ := Real.log_nonneg hl
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ R^2*Real.log R by positivity),
    mul_le_mul_of_nonneg_right h₄ h₅]

/-- `thm:rates`, k=2 via the printed multivariate chart and Fourier argument.
Both signs of b are included and R is the full signal length. -/
theorem two (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C 0 hα R ≤ M * Real.sqrt (Real.log R) / R^3 := by
  have hs : ∀ᶠ R : ℝ in atTop, 1/R^3 ≤ Real.sqrt (Real.log R) / R^3 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ))] with R hr hl
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hl) (by positivity)
  simpa only [mul_div_assoc] using
    radial (m:=fun R => Real.sqrt (Real.log R)/R^3)
      (by simpa only [mul_div_assoc] using point_two hα) hs compare_two

/-- `thm:rates`, k=3 via the printed multivariate chart and Fourier argument.
Both signs of b are included and R is the full signal length. -/
theorem three (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
      G C 1 hα R ≤ M * Real.log (Real.log R) / (R^2 * Real.log R) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hs : ∀ᶠ R : ℝ in atTop, 1/R^3 ≤ Real.log (Real.log R) / (R^2 * Real.log R) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop (0:ℝ)),ht.eventually (eventually_ge_atTop (1:ℝ))] with R hr hl hh
    change 1 ≤ Real.log (Real.log R) at hh
    field_simp
    exact (Real.log_le_self hr.le).trans (le_mul_of_one_le_right hr.le hh)
  simpa only [mul_div_assoc] using radial
    (m:=fun R => Real.log (Real.log R)/(R^2 * Real.log R))
    (by simpa only [mul_div_assoc] using point_three hα) hs compare_three

end CLRT.Chart
