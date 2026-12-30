module

public import CLRT.LossSaving
public import CLRT.LossEarlier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrable majorants for the discarded conditional loss

The two terms of the bound are controlled by the earlier exponential
moment of the gap and an ordinary subcritical Gaussian moment.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
namespace CLRT.ABC

variable {n : ℕ} {α v ν b M N t σ δ R l ρ : ℝ} {V : Set ℂ}
  {s : ℂ → ℂ} {K : ℂ → ℝ → ℝ → ℂ}

private theorem absorb_q {q : ℝ} (hq : 0 ≤ q) (hl : l < ρ) :
    (1+q) * Real.exp (l*q/2) ≤ (1+2/(ρ-l)) * Real.exp (ρ*q/2) := by
  have hd := sub_pos.mpr hl
  have hh := Real.add_one_le_exp ((ρ-l)*q/2)
  have he : q ≤ 2/(ρ-l)*Real.exp ((ρ-l)*q/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith
  have he' : 1+q ≤ (1+2/(ρ-l))*Real.exp ((ρ-l)*q/2) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp_iff.mpr (by positivity)) he
  refine (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show (ρ-l)*q/2+l*q/2 = ρ*q/2 by ring]

private def guide (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (l : ℝ) (p : Columns (n+2)) :=
  gap n hα ψ p * ((1+colSq p.2)*Real.exp (l*colSq p.2/2)) +
    (1+knownCritical n α 0) *
      ((1+colSq p.1+colSq p.2)^2 * Real.exp ((1/2)*(colSq p.1+colSq p.2)/2))

private theorem guide_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hl : l < ρ) (hi : Integrable (fun p => gap n hα ψ p * Real.exp (ρ*colSq p.2/2))
      (columnsLaw 0 0)) :
    Integrable (guide n hα ψ l) (columnsLaw 0 0) := by
  refine Integrable.add ?_ ((poly_exp_cols_integrable (k := n+2)
    (show (1/2:ℝ)<1 by norm_num) 2).const_mul (1+knownCritical n α 0))
  have hm := gap_measurable n hα ψ
  refine (hi.const_mul (1+2/(ρ-l))).mono' (by unfold colSq; fun_prop) (ae_of_all _ fun p => ?_)
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hg := (gap_mem n hα ψ p).1
  rw [Real.norm_of_nonneg (by positivity),mul_left_comm (1+2/(ρ-l))]
  exact mul_le_mul_of_nonneg_left (absorb_q hq hl) hg

private theorem guide_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (i : ℕ) (p : Columns (n+2) × ℝ × ℝ × ℝ) (hx : p.2.1 ∈ Icc (0:ℝ) 1) (l : ℝ) :
    lossFactor n hα ψ i p *
      Real.exp (max (l*colSq p.1.2/2) ((colSq p.1.2+colSq p.1.1)/4)) ≤
      guide n hα ψ l p.1 := by
  have hq : 0 ≤ colSq p.1.2 := by unfold colSq; positivity
  have hc := (critical_positive n hα 0).le
  have hg := (gap_mem n hα ψ p.1).1
  unfold guide
  rcases le_total ((colSq p.1.2+colSq p.1.1)/4) (l*colSq p.1.2/2) with h|h
  · rw [max_eq_left h]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ hg
    split
    · linarith
    exact (mul_le_of_le_one_left hq (sub_le_self _ hx.1)).trans (by linarith)
  · rw [max_eq_right h,show (colSq p.1.2+colSq p.1.1)/4 =
        (1/2)*(colSq p.1.1+colSq p.1.2)/2 by ring]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lossFactor_mem n hα ψ i p hx).2 (Real.exp_pos _).le

theorem loss_keep_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (v δ R : ℝ) (i : ℕ) (σ : ℝ) : MeasurableSet (lossKeep n α v δ R i σ) := by
  have hm := lossPhase_measurable n hα i σ
  exact (measurable_snd.fst measurableSet_Ioc).inter
    ((measurableSet_le measurable_const hm).inter (measurableSet_le
      ((measurable_const.mul hm).exp) measurable_snd.fst))

private theorem saved_bound {C D τ m : ℝ} {z : ℂ} (n : ℕ)
    (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (hv : v < 1) (hC : 0 < C)
    (hz : ∀ P ≥ (0:ℝ), ∀ x ∈ Ioc (0:ℝ) v, ¬keepAt v δ R P x →
      ‖(x:ℂ)^(s z)‖ * ‖K z P x‖ ≤ C * x^m * Real.exp (τ*P))
    (hs : ∀ q X P x : ℝ, 0 ≤ q → 0 ≤ X → x ∈ Ioc (0:ℝ) v →
      |P-q/2| ≤ 2 * Real.sqrt x * (q+X+knownCritical n α 0) →
      ¬keepAt v δ R P x → τ*P ≤ max (l*q/2) ((q+X)/4) + D)
    (p : Columns (n+2) × ℝ × ℝ × ℝ) (hx : p.2.1 ∈ Ioc (0:ℝ) v)
    (ht : p.2.2.1 ∈ Ioc (0:ℝ) 1) (hr : p.2.2.2 ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ (lossKeep n α v δ R i σ)ᶜ) :
    ‖lossSide n hα ψ s K i σ p z‖ ≤
      C * Real.exp D * (guide n hα ψ l p.1 * p.2.1^m) := by
  have hx' : p.2.1 ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hv.le⟩
  have hj := lossPhase_approx n hα i hσ p hx' (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hr)
  have hP := (lossPhase_mem n hα i hσ p hx' (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hr)).1
  have hu := hs _ _ _ _ (by unfold colSq; positivity) (by unfold colSq; positivity) hx hj hp
  have hf := (lossFactor_mem n hα ψ i p hx').1
  have hm := Real.rpow_nonneg hx.1.le m
  rw [lossSide,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hf,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hz _ hP _ hx hp) hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu)
    (mul_nonneg hC.le hm)) hf).trans ?_
  rw [Real.exp_add]
  have hg := mul_le_mul_of_nonneg_left (guide_bound n hα ψ i p hx' l)
    (show 0 ≤ C * Real.exp D * p.2.1^m by positivity)
  linarith only [hg]

/-- `sec:logproof`. The discarded part of any one of the four
conditional loss integrals has a common integrable majorant on a
complex neighborhood of every proposed endpoint. -/
theorem Profile.loss_envelope (h : Profile V s id ν v b M N K) (ht : (t:ℂ) ∈ V)
    (ht' : t ∈ Ioc (0:ℝ) 2) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (hδ : 0 < δ) (hR : 0 < R)
    (hi : ∀ᶠ a : ℝ in 𝓝[<] t, Integrable (fun p => lossSide n hα ψ s K i σ p a)
      (lossLaw (n+2) v)) :
    ∃ B, IntegrableOn B (lossKeep n α v δ R i σ)ᶜ (lossLaw (n+2) v) ∧
      ∃ U ∈ 𝓝 (t:ℂ), ∀ᵐ p ∂(lossLaw (n+2) v).restrict (lossKeep n α v δ R i σ)ᶜ,
        ∀ z ∈ U, ‖lossSide n hα ψ s K i σ p z‖ ≤ B p := by
  obtain ⟨m,τ,C,hm,hτ,hC,hk⟩ := h.loss_saving ht ht'.1 hδ hR
  obtain ⟨l,hl,hl'⟩ := exists_between hτ.2
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hl'
  have hv : ∀ᶠ a : ℝ in 𝓝 t, (a:ℂ) ∈ V :=
    (Complex.continuous_ofReal.tendsto t) (h.opened.mem_nhds ht)
  obtain ⟨a,ha,ha',haV,hia⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hρ')).and ((show ∀ᶠ a in 𝓝[<] t, a < t from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds hv).and hi))).exists
  have hρ₀ := (hτ.1.trans hl).trans hρ
  have hg := h.gap_integrable haV ⟨hρ₀.trans ha,ha'.le.trans ht'.2⟩ n hα ψ i hσ ⟨hρ₀,ha⟩ hia
  obtain ⟨D,hs⟩ := loss_phase_split (v := v) hτ.1 hl hδ _ R (critical_positive n hα 0).le
  have hm' : Integrable (fun u => u.1 ^ m) (angleLaw v) :=
    ((intervalIntegral.intervalIntegrable_rpow' hm).1).comp_fst _
  have hb := ((guide_integrable n hα ψ hρ hg).mul_prod hm').const_mul (C * Real.exp D)
  refine ⟨_,hb.restrict,_,hk,?_⟩
  filter_upwards [ae_restrict_of_ae (lossLaw_mem (n+2) v),
    ae_restrict_mem (loss_keep_meas n hα v δ R i σ).compl] with p hp hp'
  intro z hz
  exact saved_bound n hα ψ i hσ h.angle.2 hC hz hs p hp.1 hp.2.1 hp.2.2 hp'

end CLRT.ABC
