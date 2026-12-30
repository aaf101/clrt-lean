module

public import CLRT.ABCSubtractFinite
import Mathlib.Tactic.Ring

/-! Integration of the gain-weighted kernel differences in `eq:ABC`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε d v : ℝ} {z : ℂ}

/-- `eq:ABC`. The outer lag integral of a weighted finite part is
absolutely convergent for every data point. -/
theorem innerJ_integrable (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hz : z ∈ V) (q y b : ℝ) :
    IntervalIntegrable (fun ξ : ℝ =>
      (ξ:ℂ)^(exponent ν z-1)*innerJ s w z ξ q y b v) volume 0 d := by
  have hp : -1 < (exponent ν z - 1).re := by
    rw [Complex.sub_re,Complex.one_re,neg_lt_sub_iff_lt_add,lt_add_iff_pos_right]
    exact ho z hz
  have hc : ContinuousOn (fun ξ => innerJ s w z ξ q y b v) (Icc (0:ℝ) d) :=
    innerJ_continuous (z := fun _ => z) (ξ := id) h hw hv he
      isCompact_Icc (fun _ _ => hz) (mapsTo_id _) continuousOn_const continuousOn_id
      continuousOn_const continuousOn_const continuousOn_const
  exact (intervalIntegral.intervalIntegrable_cpow' hp).mul_continuousOn
    (by rw [uIcc_of_le hd.le]; exact hc)

/-- `eq:ABC`. Two mixed finite parts with common q differ by an
ordinary double integral. -/
theorem mixedJ_sub (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hz : z ∈ V) (q y₁ d₁ y₂ d₂ : ℝ) :
    mixedJ (s z) z (exponent ν z) (w z) v d q y₁ d₁ -
      mixedJ (s z) z (exponent ν z) (w z) v d q y₂ d₂ =
    ∫ ξ in Ioc (0:ℝ) d, ∫ x in Ioc (0:ℝ) v, factor (s z) (exponent ν z) (w z) ξ x *
      (J (z-ξ) q y₁ d₁ x - J (z-ξ) q y₂ d₂ x) := by
  have h₁ := innerJ_integrable h hw hv he hd ho hz q y₁ d₁
  have h₂ := innerJ_integrable h hw hv he hd ho hz q y₂ d₂
  change (∫ ξ in (0:ℝ)..d, (ξ:ℂ)^(exponent ν z-1)*innerJ s w z ξ q y₁ d₁ v) -
    (∫ ξ in (0:ℝ)..d, (ξ:ℂ)^(exponent ν z-1)*innerJ s w z ξ q y₂ d₂ v) = _
  rw [← intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_of_le hd.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ hξ
  dsimp only
  rw [← mul_sub,innerJ_sub h hw hv he hz (Ioc_subset_Icc_self hξ),
    ← integral_const_mul]
  simp only [factor,A,mul_assoc]

variable {k : ℕ}

/-- `eq:ABC`. Integrating the lag and angle at a fixed data point
retains the signed rejection difference as the outer multiplier. -/
theorem diffTerm_point (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hz : z ∈ V)
    (ψ φ : Test (Columns k)) (y₁ d₁ y₂ d₂ : Columns k → ℝ) (p : Columns k) :
    (∫ ξ in Ioc (0:ℝ) d, ∫ x in Ioc (0:ℝ) v,
      diffTerm ψ φ (s z) z (exponent ν z) (w z) y₁ d₁ y₂ d₂ (ξ,x,p)) =
    ↑(ψ.reject p-φ.reject p) *
      (mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₁ p) (d₁ p) -
       mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₂ p) (d₂ p)) := by
  rw [mixedJ_sub h hw hv he hd ho hz,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ _
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only [diffTerm]
  ring

/-- `eq:ABC`. Joint absolute integrability supplies integrability of the
data-side mixed difference. -/
theorem integrable_diffTerm_mixed (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hz : z ∈ V)
    (ψ φ : Test (Columns k)) (y₁ d₁ y₂ d₂ : Columns k → ℝ)
    (hi : Integrable (diffTerm ψ φ (s z) z (exponent ν z) (w z) y₁ d₁ y₂ d₂)
      (joint d v (columnsLaw 0 0))) :
    Integrable (fun p => ↑(ψ.reject p-φ.reject p) *
      (mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₁ p) (d₁ p) -
       mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₂ p) (d₂ p)))
      (columnsLaw 0 0) :=
  (joint_data_fubini hi).1.congr (ae_of_all _ (diffTerm_point h hw hv he hd ho hz ψ φ y₁ d₁ y₂ d₂))

/-- `eq:ABC`. Fubini and cancellation at zero recover the difference
of the two mixed kernels under the central data law. -/
theorem integral_diffTerm (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hd : 0 < d)
    (ho : ∀ z ∈ V, 0 < (exponent ν z).re) (hz : z ∈ V)
    (ψ φ : Test (Columns k)) (y₁ d₁ y₂ d₂ : Columns k → ℝ)
    (hi : Integrable (diffTerm ψ φ (s z) z (exponent ν z) (w z) y₁ d₁ y₂ d₂)
      (joint d v (columnsLaw 0 0))) :
    (∫ p, diffTerm ψ φ (s z) z (exponent ν z) (w z) y₁ d₁ y₂ d₂ p ∂joint d v (columnsLaw 0 0)) =
    ∫ p, ↑(ψ.reject p-φ.reject p) *
      (mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₁ p) (d₁ p) -
       mixedJ (s z) z (exponent ν z) (w z) v d (colSq p.2) (y₂ p) (d₂ p)) ∂columnsLaw 0 0 :=
  (joint_data_fubini hi).2.trans (integral_congr_ae
    (ae_of_all _ (diffTerm_point h hw hv he hd ho hz ψ φ y₁ d₁ y₂ d₂)))

end CLRT.ABC
