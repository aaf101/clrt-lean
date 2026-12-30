module

public import CLRT.SmallAngleBand
public import CLRT.LossTailBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the retained interval in the loss tail of `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC
variable {n : ℕ} {α q P x v δ R N t ρ b M ν σ : ℝ} {V : Set ℂ} {s : ℂ → ℂ}
variable {K : ℂ → ℝ → ℝ → ℂ}

private def bandLaw (q : ℝ) :=
  (volume.restrict (Ioc (1/q^3) (2/q^3))).prod
    ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))

private theorem band_subset (hq : 0 < q) (hv : 2/q^3 ≤ v) : bandLaw q ≤ angleLaw v :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc (by positivity) hv)) le_rfl

private theorem band_mass (hq : 0 < q) : (bandLaw q).real univ = 1/q^3 := by
  have hh : 2/q^3 - 1/q^3 = 1/q^3 := by ring
  rw [show (univ : Set (ℝ × ℝ × ℝ)) = univ ×ˢ univ ×ˢ univ by simp]
  simp only [measureReal_def,bandLaw,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Ioc,hh,sub_zero,ENNReal.ofReal_one,mul_one,
    ENNReal.toReal_ofReal (show 0 ≤ 1/q^3 by positivity)]

private theorem band_comp {f : ℝ × ℝ × ℝ → ℝ} (hq : 0 < q) (hv : 2/q^3 ≤ v)
    (hi : Integrable f (angleLaw v)) (hn : ∀ u, 0 ≤ f u) {c : ℝ}
    (hc : ∀ u : ℝ × ℝ × ℝ, u.1 ∈ retainedBand q → u.2.1 ∈ Icc (0:ℝ) 1 →
      u.2.2 ∈ Icc (0:ℝ) 1 → c ≤ f u) :
    (1/q^3)*c ≤ ∫ u, f u ∂angleLaw v := by
  have ha := band_subset hq hv
  let : IsFiniteMeasure (bandLaw q) := isFiniteMeasure_of_le _ ha
  refine le_trans ?_ (integral_mono_measure ha (ae_of_all _ hn) hi)
  rw [← band_mass hq,← smul_eq_mul,← integral_const]
  apply integral_mono_ae (integrable_const _) (hi.mono_measure ha)
  have hm : ∀ᵐ u ∂bandLaw q, u.1 ∈ Ioc (1/q^3) (2/q^3) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm,ae_mono ha (angleLaw_mem v)] with u hu hu'
  exact hc u (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hu'.2.1)
    (Ioc_subset_Icc_self hu'.2.2)


def keptNorm (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (v δ R : ℝ) (i : ℕ) (σ t : ℝ)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) :=
  ‖(lossKeep n α v δ R i σ).indicator (fun u => lossSide n hα ψ s K i σ u t) p‖

/-- `sec:logproof`. Integration on q⁻³ ≤ x ≤ 2q⁻³ costs precisely
three additional powers of q. The lag integral costs (exponent ν t).re. -/
theorem Profile.band_integral (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : 0 < t) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ q : ℝ in atTop, ∀ ψ, ∀ i : ℕ, ∀ σ ∈ Icc (-1:ℝ) 1,
      ∀ p : Columns (n+2), colSq p.2 = q → colSq p.1 ≤ 16*q →
      let F := fun u => keptNorm n hα ψ s K v δ R i σ t (p,u)
      Integrable F (angleLaw v) →
      gap n hα ψ p * (b * Real.exp (-t) * (Real.exp (t*q/2) / q^((exponent ν t).re+3))) ≤
        ∫ u, F u ∂angleLaw v := by
  have hh := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  filter_upwards [h.band_lower ht ht' n hα hδ R, hh.eventually (eventually_le_nhds h.angle.1)]
    with q hq hv ψ i σ hσ p hp hX F hi
  have hq' : 0 < q := by linarith [hq.1]
  have hl (u : ℝ × ℝ × ℝ) (hx : u.1 ∈ retainedBand q) (hy : u.2.1 ∈ Icc (0:ℝ) 1)
      (hr : u.2.2 ∈ Icc (0:ℝ) 1) :
      gap n hα ψ p * ((b * Real.exp (-t)) * (Real.exp (t*q/2) / q^(exponent ν t).re)) ≤
        F u := by
    obtain ⟨hk,hL⟩ := hq.2 ψ i σ hσ (p,u) hp hX hx hy hr
    unfold F keptNorm
    rw [indicator_of_mem hk]
    exact hL
  refine le_trans ?_ (band_comp hq' hv hi (fun _ => norm_nonneg _) hl)
  rw [Real.rpow_add hq',show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  exact le_of_eq (by ring)

private theorem absorb_band {c D : ℝ} (hc : 0 < c) (hl : ρ < t) :
    ∀ᶠ q : ℝ in atTop,
      Real.exp (ρ*q/2) ≤ c * (Real.exp (t*q/2) / q^D) := by
  have hh := tendsto_exp_mul_div_rpow_atTop D ((t-ρ)/2) (by linarith)
  filter_upwards [hh.eventually (eventually_ge_atTop (1/c))] with q hq
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀' hc).mp hq) (Real.exp_pos (ρ*q/2)).le
  rwa [mul_one,mul_left_comm (Real.exp (ρ*q/2)),← mul_div_assoc,← Real.exp_add,
    show ρ*q/2+(t-ρ)/2*q = t*q/2 by ring] at h

private theorem off_band {q X Q : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 2)
    (hq : 0 ≤ q) (hX : 0 ≤ X) (hQ : 0 ≤ Q) (hout : ¬(Q ≤ q ∧ X ≤ 16*q)) :
    Real.exp (ρ*q/2) ≤ Real.exp Q * Real.exp ((1/2)*(X+q)/2) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have hu := mul_le_mul_of_nonneg_right hρ.2 hq
  by_cases h : Q ≤ q
  · have hm : 16*q < X := lt_of_not_ge fun hX' => hout ⟨h,hX'⟩
    linarith
  · linarith

/-- `sec:logproof`. Even the retained part of a single loss integral controls
all lower-exponent moments of the gap. This uses the explicit comparison band. -/
theorem Profile.gap_integrable_kept (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : t ∈ Ioc (0:ℝ) 2) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (R : ℝ)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (hρ : ρ ∈ Ioo (0:ℝ) t) (hi : IntegrableOn (fun p => lossSide n hα ψ s K i σ p t)
      (lossKeep n α v δ R i σ) (lossLaw (n+2) v)) :
    Integrable (fun p => gap n hα ψ p * Real.exp (ρ*colSq p.2/2)) (columnsLaw 0 0) := by
  let f := keptNorm n hα ψ s K v δ R i σ t
  have hf : Integrable f ((columnsLaw 0 0).prod (angleLaw v)) :=
    (hi.integrable_indicator (loss_keep_meas n hα v δ R i σ)).norm
  have hb := h.lower
  have hlo := h.band_integral ht ht'.1 n hα hδ R
  have hhi := absorb_band (D := (exponent ν t).re+3)
    (show 0 < b*Real.exp (-t) by positivity) hρ.2
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hlo.and hhi)
  let Q' := max Q 0
  let C := (1+knownCritical n α 0)*Real.exp Q'
  have hc := critical_positive n hα 0
  have hg := (poly_exp_cols_integrable (k:=n+2) (show (1/2:ℝ)<1 by norm_num) 2).const_mul C
  have hm := gap_measurable n hα ψ
  refine (hf.integral_prod_left.add hg).mono' (by unfold colSq; fun_prop) ?_
  filter_upwards [hf.prod_right_ae] with p hp
  have hgap := gap_mem n hα ψ p
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hX : 0 ≤ colSq p.1 := by unfold colSq; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hgap.1 (Real.exp_pos _).le)]
  dsimp only [Pi.add_apply,C]
  by_cases hin : Q' ≤ colSq p.2 ∧ colSq p.1 ≤ 16*colSq p.2
  · obtain ⟨hh,he⟩ := hQ _ ((le_max_left _ _).trans hin.1)
    exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left he hgap.1).trans
      (hh ψ i σ hσ p rfl hin.2 hp)) (by positivity)
  · have he := off_band ⟨hρ.1,hρ.2.le.trans ht'.2⟩ hq hX (le_max_right _ _) hin
    refine le_add_of_nonneg_of_le (integral_nonneg fun _ => norm_nonneg _) ?_
    exact (mul_le_mul hgap.2 he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

end CLRT.ABC
