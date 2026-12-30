module

public import CLRT.DirectionUpperEnergy
public import CLRT.DirectionUpperComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From logarithmic weights to cap averages in dimension three. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open FirstOrder

variable {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem weight_integral {R D : ℝ} (hr : 1 ≤ R) (hl : 1 ≤ Real.log R)
    (hd : R ≤ D) {v : Fin 3 → ℝ} (hv : colSq v = 1)
    {g : (Fin 3 → ℝ) → ℝ} (hi : Integrable g (directions 3))
    (hn : ∀ u, colSq u = 1 → 0 ≤ g u) :
    Real.log R ^ 2 * (∫ u in cap v (aperture/D^2), g u ∂directions 3) ≤
      ∫ u, (weight v R u)^2 * g u ∂directions 3 := by
  have hR := zero_lt_one.trans_le hr
  have ht (u) (hu : colSq u = 1) : weight v R u ≤ 4*R :=
    (weight_range hv hr hu).2.trans
      (mul_le_mul_of_nonneg_left (slope_range _ hR _).2 (by norm_num))
  have hw : Integrable (fun u => (weight v R u)^2 * g u) (directions 3) := by
    refine hi.bdd_mul (c := (4*R)^2) ((weight_meas v R).pow_const 2).aestronglyMeasurable
      ((directions_unit 0).mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (weight_range hv hr hu).1 (ht u hu) _
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := cap v (aperture/D^2)) hw
    ((directions_unit 0).mono fun u hu => mul_nonneg (sq_nonneg _) (hn u hu)))
  apply integral_mono_ae (hi.const_mul _).integrableOn hw.integrableOn
  filter_upwards [ae_restrict_of_ae (directions_unit 0),ae_restrict_mem (cap_meas v _)] with u hu hx
  apply mul_le_mul_of_nonneg_right _ (hn u hu)
  apply pow_le_pow_left₀ (zero_le_one.trans hl)
  apply weight_cap hv hu hR
  exact le_trans hx (div_le_div₀ zero_le_one aperture_range.2 (sq_pos_of_pos hR)
    (pow_le_pow_left₀ hR.le hd 2))

/-- On every cap smaller than physical radius one, the total gain
with respect to the probability measure on directions is bounded by
an inverse fourth power times an inverse logarithm. -/
theorem Weighted.disk (h : Weighted 1 hα) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → 1 ≤ Real.log R →
      ∀ C ψ, Rates.feasible C 1 hα ψ → ∀ a b : ℝ, a^2+b^2 = R^2 → a^2 ≤ b^2 →
      ∀ D ≥ R, ∀ v : Fin 3 → ℝ, colSq v = 1 →
        (∫ u in cap v (aperture/D^2), Rates.gain (columnsLaw (a • u) (b • u)) ψ
          (clrtLevel 1 hα).1 ∂directions 3) ≤ K/(R^4 * Real.log R) := by
  obtain ⟨K,hK,hf⟩ := h
  obtain ⟨A,hA,ha⟩ := energy
  refine ⟨4*K*A,by positivity,?_⟩
  intro R hr hl C ψ hψ a b he hab D hd v hv
  have hR := zero_lt_one.trans_le hr
  have hL := zero_lt_one.trans_le hl
  have hb : b ≠ 0 := by intro e; subst b; nlinarith
  have hs (u) (hu : colSq u = 1) : weight v R u ∈ Icc (0:ℝ) (4*R) ∧
      slope v R u ∈ Icc (0:ℝ) (4*R) := by
    have hh := slope_range v hR u
    have hw := weight_range hv hr hu
    exact ⟨⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_left hh.2 (by norm_num))⟩,
      hh.1,hh.2.trans (by linarith)⟩
  have h₁ := hf C ψ hψ a b hab hb (weight v R) (slope v R)
    (weight_meas _ _) (slope_meas _ _) ⟨_,hs⟩ (fun u w _ _ => weight_change _ hR _ _)
  have h₂ := weight_integral hr hl hd hv (gain_int ψ (clrtLevel 1 hα).1 a b)
    (Rates.feasible_nonneg hψ a b)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b^4 by positivity)).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (ha R hr hl v hv) hK.le))
  have hq : R^4 ≤ 4*b^4 := by
    have ht := pow_le_pow_left₀ (sq_nonneg R) (show R^2 ≤ 2*b^2 by linarith) 2
    linarith
  have hg : 0 ≤ ∫ u in cap v (aperture/D^2), Rates.gain (columnsLaw (a • u) (b • u)) ψ
      (clrtLevel 1 hα).1 ∂directions 3 := integral_nonneg_of_ae
    (ae_restrict_of_ae ((directions_unit 0).mono fun u hu => Rates.feasible_nonneg hψ a b u hu))
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hL).mp
  have h₄ := mul_le_mul_of_nonneg_right hq (mul_nonneg (sq_nonneg (Real.log R)) hg)
  linarith only [h₃,h₄]

end CLRT.DirectionUpper
