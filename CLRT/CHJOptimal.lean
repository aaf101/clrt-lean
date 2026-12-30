module

public import CLRT.CHJQuantile
public import CLRT.CHJScoreBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.CHJ
open Conditional (gaussian)

variable {k : ℕ} {α δ R : ℝ}

private theorem gain_sign (j : Fin k) (δ : ℝ) (hR : 0 < R)
    (ha : Atomless (logScore (k := k) δ R)) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns k)) (t s : Fin k → ℝ)
    (hne : logScore δ R (s,t) ≠ threshold (logScore δ R) α t) :
    let φ := rule (logScore δ R) (logScore_measurable k δ R) ha hα
    let D := φ.reject (s,t) - ψ.reject (s,t)
    let r := Real.exp (threshold (logScore δ R) α t * R)
    0 ≤ D * (score δ R (s,t)-r) ∧
      (D * (score δ R (s,t)-r) = 0 → φ.reject (s,t) = ψ.reject (s,t)) := by
  intro φ D r
  have hs := score_pos j δ R (s,t)
  rcases hne.lt_or_gt with h | h
  · have ht : score δ R (s,t) < r := (Real.log_lt_iff_lt_exp hs).mp ((div_lt_iff₀ hR).mp h)
    have hh : φ.reject (s,t) = 0 := ite_eq_right h.not_gt
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hh.le.trans (ψ.bounds _).1))
      (sub_nonpos.mpr ht.le), fun he => sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (sub_ne_zero.mpr ht.ne))⟩
  · have ht : r < score δ R (s,t) := (Real.lt_log_iff_exp_lt hs).mp ((lt_div_iff₀ hR).mp h)
    have hh : φ.reject (s,t) = 1 := ite_eq_left h
    exact ⟨mul_nonneg (sub_nonneg.mpr ((ψ.bounds _).2.trans hh.ge)) (sub_nonneg.mpr ht.le),
      fun he => sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht.ne'))⟩


private def diffScore (φ ψ : Test (Columns k)) (δ R : ℝ) (p : Columns k) :=
  (φ.reject p - ψ.reject p) * score δ R p

private theorem cond_optimal (j : Fin k) (δ : ℝ) (hR : 0 < R)
    (ha : Atomless (logScore (k := k) δ R)) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns k)) (t : Fin k → ℝ) (hs : conditionalRejection ψ t = α) :
    let φ := rule (logScore δ R) (logScore_measurable k δ R) ha hα
    Integrable (fun s => diffScore φ ψ δ R (s,t)) (gaussian 0) →
      0 ≤ (∫ s, diffScore φ ψ δ R (s,t) ∂gaussian 0) ∧
      ((∫ s, diffScore φ ψ δ R (s,t) ∂gaussian 0) = 0 →
        ∀ᵐ s ∂gaussian 0, φ.reject (s,t) = ψ.reject (s,t)) := by
  intro φ hi
  let r := Real.exp (threshold (logScore δ R) α t * R)
  let D := fun s => φ.reject (s,t) - ψ.reject (s,t)
  have hi₀ (τ : Test (Columns k)) : Integrable (fun s => τ.reject (s,t)) (gaussian 0) := by
    let f : Test (Fin k → ℝ) :=
      ⟨fun s => τ.reject (s,t),τ.measurable.comp (measurable_id.prodMk measurable_const),
       fun _ => τ.bounds _⟩
    exact f.integrable _
  have hd : Integrable D (gaussian 0) := (hi₀ φ).sub (hi₀ ψ)
  have hd₀ : (∫ s, D s ∂gaussian 0) = 0 := by
    unfold D
    rw [integral_sub (hi₀ φ) (hi₀ ψ)]
    exact sub_eq_zero.mpr ((rule_conditional _ _ ha hα t).trans hs.symm)
  let g := fun s => diffScore φ ψ δ R (s,t) - D s * r
  have hg : Integrable g (gaussian 0) := hi.sub (hd.mul_const r)
  have he : (∫ s, g s ∂gaussian 0) = ∫ s, diffScore φ ψ δ R (s,t) ∂gaussian 0 := by
    unfold g
    rw [integral_sub hi (hd.mul_const r),integral_mul_const,hd₀,zero_mul,sub_zero]
  have hb : ∀ᵐ s ∂gaussian 0, 0 ≤ g s ∧ (g s = 0 → φ.reject (s,t) = ψ.reject (s,t)) := by
    filter_upwards [ha t (threshold (logScore δ R) α t)] with s hne
    have heq : g s = D s * (score δ R (s,t)-r) := (mul_sub _ _ _).symm
    rw [heq]
    exact gain_sign j δ hR ha hα ψ t s hne
  have hn : 0 ≤ᵐ[gaussian 0] g := hb.mono fun _ h => h.1
  rw [← he]
  refine ⟨integral_nonneg_of_ae hn, fun h => ?_⟩
  filter_upwards [hb,(integral_eq_zero_iff_of_nonneg_ae hn hg).mp h] with s h₁ h₂
  exact h₁.2 h₂


private theorem weighted_int (ψ : Test (Columns k)) (hi : Integrable (score (k := k) δ R) (columnsLaw 0 0)) :
    Integrable (fun p => ψ.reject p * score δ R p) (columnsLaw 0 0) := by
  refine hi.bdd_mul (c := 1) ψ.measurable.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (ψ.bounds p).1]
  exact (ψ.bounds p).2

/-- Conditional maximization in `sec:chjproof`, integrated over T.
The threshold may vary with T. Its integrability is unnecessary. -/
theorem score_optimal (j : Fin k) (δ : ℝ) (hR : 0 < R)
    (ha : Atomless (logScore (k := k) δ R)) (hα : α ∈ Ioo (0:ℝ) 1)
    (hi : Integrable (score (k := k) δ R) (columnsLaw 0 0))
    (ψ : Test (Columns k)) (hs : CondSimilar α ψ) :
    let φ := rule (logScore δ R) (logScore_measurable k δ R) ha hα
    let E := fun τ : Test (Columns k) => ∫ p, τ.reject p * score δ R p ∂columnsLaw 0 0
    E ψ ≤ E φ ∧ (E ψ = E φ ↔ ψ.reject =ᵐ[columnsLaw 0 0] φ.reject) := by
  intro φ E
  let F := diffScore φ ψ δ R
  have he : F = (fun p => φ.reject p * score δ R p) - (fun p => ψ.reject p * score δ R p) := by
    funext p
    exact sub_mul _ _ _
  have hf : Integrable F ((gaussian 0).prod (gaussian 0)) := by
    rw [he]
    exact (weighted_int φ hi).sub (weighted_int ψ hi)
  let G := fun t => ∫ s, F (s,t) ∂gaussian 0
  have hg : Integrable G (gaussian 0) := hf.integral_prod_right
  have h₁ : (∫ t, G t ∂gaussian 0) = E φ - E ψ := by
    unfold G
    rw [← integral_prod_symm F hf,he]
    exact integral_sub' (weighted_int φ hi) (weighted_int ψ hi)
  have h₂ : ∀ᵐ t ∂gaussian 0, 0 ≤ G t ∧
      (G t = 0 → ∀ᵐ s ∂gaussian 0, φ.reject (s,t) = ψ.reject (s,t)) := by
    filter_upwards [hf.prod_left_ae,hs 0] with t ht hsize
    exact cond_optimal j δ hR ha hα ψ t hsize ht
  have hn : 0 ≤ᵐ[gaussian 0] G := h₂.mono fun _ h => h.1
  refine ⟨sub_nonneg.mp (h₁ ▸ integral_nonneg_of_ae hn),?_,?_⟩
  · intro eq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hg).mp (h₁.trans (sub_eq_zero.mpr eq.symm))
    have hm := measurableSet_eq_fun φ.measurable ψ.measurable
    apply Filter.EventuallyEq.symm
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm (p := fun s t => φ.reject (s,t) = ψ.reject (s,t)) hm).mpr
    filter_upwards [h₂,hz] with t ht heq
    exact ht.2 heq
  · intro eq
    exact integral_congr_ae (eq.mono fun p hp => congrArg (· * score δ R p) hp)

end CLRT.CHJ
