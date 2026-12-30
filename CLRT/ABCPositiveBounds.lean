module

public import CLRT.ABCPositiveDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the conditional loss representation in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {n : ℕ} {α L D ν v σ : ℝ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

theorem angleLaw_mem (v : ℝ) :
    ∀ᵐ p ∂angleLaw v, p.1 ∈ Ioc (0:ℝ) v ∧ p.2.1 ∈ Ioc (0:ℝ) 1 ∧
      p.2.2 ∈ Ioc (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))))

theorem lossLaw_mem (k : ℕ) (v : ℝ) :
    ∀ᵐ p ∂lossLaw k v, p.2.1 ∈ Ioc (0:ℝ) v ∧ p.2.2.1 ∈ Ioc (0:ℝ) 1 ∧
      p.2.2.2 ∈ Ioc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (angleLaw_mem v)

theorem yPath_mem (n : ℕ) (α : ℝ) (p : Columns (n+2)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    yPath n α p t ∈ Icc (min (yStat p) (yBound n α p)) (max (yStat p) (yBound n α p)) := by
  unfold yPath
  refine ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (abs_nonneg _)),?_⟩
  rw [add_comm,← le_sub_iff_add_le,max_sub_min_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

theorem lossPhase_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (p : Columns (n+2) × ℝ × ℝ × ℝ)
    (hx : p.2.1 ∈ Icc (0:ℝ) 1) (ht : p.2.2.1 ∈ Icc (0:ℝ) 1)
    (hr : p.2.2.2 ∈ Icc (0:ℝ) 1) :
    lossPhase n α i σ p ∈ Icc (0:ℝ) ((colSq p.1.1 + colSq p.1.2 + knownCritical n α 0)/2) := by
  have h₁ := stats_data n hα
  have h₂ := stats_bound n hα
  have hp := yPath_mem n α p.1 ht
  have hy := (le_min (h₁.yn p.1) (h₂.yn p.1)).trans hp.1
  have hz := (add_le_add_left hp.2 (dStat p.1))
  rw [← max_add_add_right] at hz
  have hb := hz.trans (max_le (h₁.bound p.1) (h₂.bound p.1))
  have h : (if i = 1 then σ else σ * p.2.2.2) ∈ Icc (-1:ℝ) 1 := by
    split
    · exact hσ
    · exact ⟨by nlinarith [hr.2,mul_le_mul_of_nonneg_right hσ.1 hr.1],
        (mul_le_of_le_one_left hr.1 hσ.2).trans hr.2⟩
  have ht' := phase_bounds (q := colSq p.1.2) (by unfold colSq; positivity) hy
    (h₁.dn p.1) hx h
  exact ⟨ht'.1,ht'.2.trans (by linarith only [hb])⟩

theorem lossFactor_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (p : Columns (n+2) × ℝ × ℝ × ℝ) (hx : p.2.1 ∈ Icc (0:ℝ) 1) :
    lossFactor n hα ψ i p ∈ Icc (0:ℝ)
      ((1+knownCritical n α 0) * (1+colSq p.1.1+colSq p.1.2)^2) := by
  have he : 0 ≤ colSq p.1.1 := by unfold colSq; positivity
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hc := (critical_positive n hα 0).le
  have hj : (if i = 1 then 1 else (1 - p.2.1) * colSq p.1.2) ∈
      Icc (0:ℝ) (1+colSq p.1.1+colSq p.1.2) := by
    split
    · exact ⟨zero_le_one,by linarith⟩
    · exact ⟨mul_nonneg (sub_nonneg.mpr hx.2) hq,
        (mul_le_of_le_one_left hq (sub_le_self _ hx.1)).trans (by linarith)⟩
  have hm := reject_norm ψ (clrtLevel n hα).1 p.1
  rw [Complex.norm_real,Real.norm_eq_abs] at hm
  have h₁ := stats_data n hα
  have h₂ := stats_bound n hα
  have hb : |yBound n α p.1 - yStat p.1| ≤ colSq p.1.1 + knownCritical n α 0 :=
    abs_le.mpr ⟨by linarith [h₁.bound p.1,h₂.yn p.1,h₁.dn p.1],
      by linarith [h₂.bound p.1,h₁.yn p.1,h₁.dn p.1]⟩
  unfold lossFactor
  refine ⟨mul_nonneg (by positivity) hj.1,?_⟩
  rw [sq,← mul_assoc (1+knownCritical n α 0)]
  refine mul_le_mul ?_ hj.2 hj.1 (by positivity)
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
  refine ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hb).trans ?_
  nlinarith [mul_nonneg hc he,mul_nonneg hc hq]

theorem lossFactor_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) : Measurable (lossFactor n hα ψ i) := by
  have hm := ψ.measurable
  have hm' := (clrtLevel n hα).1.measurable
  have hy := (stats_data n hα).ym
  have hY := (stats_bound n hα).ym
  unfold lossFactor colSq
  split_ifs <;> fun_prop

theorem lossPhase_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ) (σ : ℝ) :
    Measurable (lossPhase n α i σ) := by
  have hy := (stats_data n hα).ym
  have hd := (stats_data n hα).dm
  have hY := (stats_bound n hα).ym
  unfold lossPhase pathPhase phase yPath colSq
  split_ifs <;> fun_prop

/-- The lagged exponential grows at a rate strictly below Gaussian decay. -/
theorem lossPhase_exp (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) (hx : p.2.1 ∈ Icc (0:ℝ) 1)
    (ht : p.2.2.1 ∈ Icc (0:ℝ) 1) (hr : p.2.2.2 ∈ Icc (0:ℝ) 1)
    {ξ : ℝ} (hξ : ξ ∈ Icc (0:ℝ) L) :
    ‖Complex.exp (((L:ℂ)-ξ) * lossPhase n α i σ p)‖ ≤
      Real.exp (L*knownCritical n α 0/2) * Real.exp (L*(colSq p.1.1+colSq p.1.2)/2) := by
  have h := lossPhase_mem n hα i hσ p hx ht hr
  rw [Complex.norm_exp,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← Real.exp_add]
  refine Real.exp_le_exp.mpr ((mul_le_mul (sub_le_self _ hξ.1) h.2 h.1
    (hξ.1.trans hξ.2)).trans_eq ?_)
  ring

end CLRT.ABC
