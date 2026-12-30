module

public import CLRT.GainTailAngular
public import CLRT.GainTailIntegrable

/-! Dominating the discarded part near the real abscissa in `eq:ABC`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

variable {δ R : ℝ}

private theorem Profile.rates (h : Profile V s f ν v b M N K)
    (ht : (t:ℂ) ∈ V) (hδ : 0 < δ) :
    ∃ σ ρ r : ℝ, -1 < σ ∧ σ < (s t).re ∧ (f t).re < ρ ∧
      ∀ᶠ z in 𝓝 (t:ℂ), z ∈ V ∧ r < (f z).re ∧ ρ-r ≤ δ*(1+2*σ-(s z).re)/2 := by
  let e := 1+(s t).re
  have he : 0 < e := by unfold e; linarith [(h.strip_s _ ht).1]
  have hp := mul_pos hδ he
  let r := (f t).re - δ*e/16
  let σ := (s t).re-e/4
  let ρ := (f t).re + δ*e/16
  have hs : -1 < σ := by
    unfold σ e
    linarith [(h.strip_s _ ht).1]
  have hr : r < (f t).re := by unfold r; linarith
  have hu : (s t).re < (s t).re+e/4 := by linarith
  refine ⟨σ,ρ,r,hs,by unfold σ; linarith,by unfold ρ; linarith,?_⟩
  have hf := (Complex.continuous_re.continuousAt.comp (h.analytic_f _ ht).continuousAt)
  have ha := (Complex.continuous_re.continuousAt.comp (h.analytic_s _ ht).continuousAt)
  have hf' : ∀ᶠ z in 𝓝 (t:ℂ), r < (f z).re := hf.eventually (lt_mem_nhds hr)
  have ha' : ∀ᶠ z in 𝓝 (t:ℂ), (s z).re < (s t).re+e/4 := ha.eventually (gt_mem_nhds hu)
  filter_upwards [h.opened.mem_nhds ht,hf',ha'] with z hz h₁ h₂
  refine ⟨hz,h₁,?_⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂.le hδ.le
  unfold σ r ρ
  unfold e at *
  linarith

private theorem Profile.gain_dom (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hw : Rates.feasible C n hα ψ) (hδ : 0 < δ) (hR : 0 < R)
    (hi : ∀ᶠ l : ℝ in 𝓝[<] t, Integrable
      (fun p => gainSide ψ (FirstOrder.clrtLevel n hα).1 s K p l) (gainLaw (n+2) v)) :
    ∃ σ ρ : ℝ, σ < (s t).re ∧ (f t).re < ρ ∧
      IntegrableOn (realGain ψ (FirstOrder.clrtLevel n hα).1 σ ρ)
        (gainKeep (n+2) v δ R)ᶜ (gainLaw (n+2) v) := by
  obtain ⟨σ,ρ,r,hσ,hs,hρ,hl⟩ := h.rates ht hδ
  have he := (Complex.continuous_ofReal.tendsto t).eventually hl
  obtain ⟨l,hli,hlt,hr,hu⟩ := (hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨σ,ρ,hs,hρ,?_⟩
  exact realGain_discarded hw h.angle hδ hR (h.strip_s _ hlt) hσ hu
    (h.realGain_integrable hlt hw hli hr)

/-- `sec:logproof`. A single integrable majorant for the gain side on the
discarded set, throughout a complex neighborhood of the putative abscissa. -/
theorem Profile.gain_envelope (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hw : Rates.feasible C n hα ψ) (hδ : 0 < δ) (hR : 0 < R)
    (hi : ∀ᶠ l : ℝ in 𝓝[<] t, Integrable
      (fun p => gainSide ψ (FirstOrder.clrtLevel n hα).1 s K p l) (gainLaw (n+2) v)) :
    ∃ B : ((Fin (n+2) → ℝ) × ℝ) → ℝ,
      IntegrableOn B (gainKeep (n+2) v δ R)ᶜ (gainLaw (n+2) v) ∧
      ∃ U ∈ 𝓝 (t:ℂ), ∀ᵐ p ∂(gainLaw (n+2) v).restrict (gainKeep (n+2) v δ R)ᶜ,
        ∀ z ∈ U, ‖gainSide ψ (FirstOrder.clrtLevel n hα).1 s K p z‖ ≤ B p := by
  obtain ⟨σ,ρ,hσ,hρ,hi'⟩ := h.gain_dom ht hw hδ hR hi
  obtain ⟨A,hA,hk⟩ := h.local_upper ht hρ
  have hs : ∀ᶠ z in 𝓝 (t:ℂ), σ < (s z).re :=
    (Complex.continuous_re.continuousAt.comp (h.analytic_s _ ht).continuousAt).eventually
      (lt_mem_nhds hσ)
  refine ⟨_, hi'.const_mul A, _,hk.and hs,?_⟩
  filter_upwards [ae_restrict_of_ae (gainLaw_mem (n+2) v)] with p hp
  intro z hz
  have hu := hp.2.trans h.angle.2.le
  have hg := (gainFactor_bounds hw p ⟨hp.1,hu⟩).1
  have ht := Real.rpow_le_rpow_of_exponent_ge hp.1 hu hz.2.le
  rw [norm_gain_eq hp.1 hg]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht hg)
    (hz.1 _ (Q_nonneg _) _ (Ioc_subset_Icc_self hp)) (norm_nonneg _)
    (mul_nonneg hg (Real.rpow_nonneg hp.1.le _))).trans_eq ?_
  simp only [realGain]
  ring

end CLRT.ABC
