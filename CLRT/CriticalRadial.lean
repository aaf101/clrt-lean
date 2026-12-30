module

public import CLRT.CriticalRadialMass
public import CLRT.CriticalBoundaryRegular
public import CLRT.AngularLagDomain

/-! Endpoint domination and passage to the limit for the boundary at angle zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

private theorem near_one (h : CriticalBranch U s) :
    ∀ᶠ t : ℝ in 𝓝[≤] 1, (t:ℂ) ∈ U :=
  ((Complex.continuous_ofReal.tendsto 1).eventually
    (show ∀ᶠ z in 𝓝 ((1:ℝ):ℂ), z ∈ U by
      rw [Complex.ofReal_one]
      exact h.opened.mem_nhds h.contains)).filter_mono nhdsWithin_le_nhds

/-- `sec:rapid`. The discarded radial tail of the zero-angle term has an
integrable majorant even at the critical scale one. -/
theorem critical_zero_dom (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) (h : CriticalBranch U s) (hw : Solution U F s w 1 D ((n:ℝ)+1) ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (he : v*(1+Real.exp ε)<1) :
    ∃ B : Columns (n+2) → ℝ, Integrable B (columnsLaw 0 0) ∧
      ∀ᶠ t : ℝ in 𝓝[≤] 1, ∀ p : Columns (n+2),
        ‖W s w ((n:ℝ)+1) D t (colSq p.2) (knownCritical n α (colSq p.2)) (dStat p) 0‖ ≤ B p := by
  let r := ((n:ℝ)+1)/2 - 1/4
  have hr : 0 < r := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨B,hB,hb⟩ := critical_lag_bound n hα ht h hw hd hv he hr
  have hmass := critical_product_int n (p := r+1) (by unfold r; push_cast; linarith)
  have hc : Continuous (fun t : ℝ => t*((n:ℝ)+1)/2) := by fun_prop
  have hl : ∀ᶠ t : ℝ in 𝓝[≤] 1, r < t*((n:ℝ)+1)/2 :=
    ((hc.tendsto _).eventually (lt_mem_nhds
      (show r < 1*((n:ℝ)+1)/2 by unfold r; linarith))).filter_mono nhdsWithin_le_nhds
  refine ⟨_,hmass.const_mul B,?_⟩
  filter_upwards [near_one h,hl,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds hd.2)] with t hu ht' ht₁ hD
  intro p
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  refine (hb t hu hD.le ht₁ ht'.le _ _ hq (dStat_nonneg p)).trans ?_
  have hs : 1+dStat p ≤ 1+colSq p.1 := by unfold dStat; linarith [yStat_nonneg p]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith [dStat_nonneg p]) hs 3) hB.le) (by positivity)

def criticalEdge (n : ℕ) (α : ℝ) (ψ φ : Test (Columns (n+2))) (s : ℂ → ℂ)
    (w : ℂ → ℕ → ℝ → ℂ) (D : ℝ) (t : ℝ) (p : Columns (n+2)) :=
  (↑(ψ.reject p - φ.reject p):ℂ) *
    W s w ((n:ℝ)+1) D t (colSq p.2) (knownCritical n α (colSq p.2)) (dStat p) 0

theorem criticalEdge_measurable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ φ : Test (Columns (n+2))) (hw : Solution U F s w 1 D ((n:ℝ)+1) ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (ht : (t:ℂ) ∈ U) :
    Measurable (criticalEdge n α ψ φ s w D t) := by
  have hq : Measurable (fun p : Columns (n+2) => colSq p.2) := by unfold colSq; fun_prop
  exact (Complex.continuous_ofReal.measurable.comp (ψ.measurable.sub φ.measurable)).mul
    (W_measurable hw ht hd.1.le hq ((knownCritical_measurable n hα).comp hq)
      dStat_measurable measurable_const)

theorem criticalEdge_limit (n : ℕ) {α : ℝ} (ψ φ : Test (Columns (n+2)))
    (h : CriticalBranch U s) (hw : Solution U F s w 1 D ((n:ℝ)+1) ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (p : Columns (n+2)) :
    Tendsto (fun t => criticalEdge n α ψ φ s w D t p) (𝓝[≤] (1:ℝ))
      (𝓝 (criticalEdge n α ψ φ s w D 1 p)) := by
  let V := U ∩ {z : ℂ | 0 < (exponent ((n:ℝ)+1) z).re}
  have ho : IsOpen V := h.opened.inter (isOpen_lt continuous_const
    (show Continuous (fun z : ℂ => (exponent ((n:ℝ)+1) z).re) by unfold exponent; fun_prop))
  have h₁ : (1:ℂ) ∈ V := by
    refine ⟨h.contains,?_⟩
    simp [exponent]
    positivity
  have hh := h.restrict ho h₁ inter_subset_left
  have h₀ : ((1:ℝ):ℂ) ∈ V := by simpa using h₁
  have ha := (W_analytic hh (hw.restrict inter_subset_left) hv he (fun _ hz => hz.2)
    (colSq p.2) (knownCritical n α (colSq p.2)) (dStat p) (x := 0) ⟨le_rfl,hv.le⟩) _ h₀
  exact ((ha.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto _)).const_mul
    (↑(ψ.reject p - φ.reject p):ℂ)).mono_left nhdsWithin_le_nhds

theorem criticalEdge_integrable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) (ψ φ : Test (Columns (n+2))) (h : CriticalBranch U s)
    (hw : Solution U F s w 1 D ((n:ℝ)+1) ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (he : v*(1+Real.exp ε)<1) :
    ∀ᶠ t : ℝ in 𝓝[≤] 1, Integrable (criticalEdge n α ψ φ s w D t) (columnsLaw 0 0) := by
  obtain ⟨B,hB,hb⟩ := critical_zero_dom n hα ht h hw hd hv he
  filter_upwards [near_one h,hb] with t hu hbound
  refine hB.mono' (criticalEdge_measurable n hα ψ φ hw hd hu).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [criticalEdge,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans (hbound p)

/-- `sec:rapid`. The entire endpoint term converges to the right-hand
side at one, with the extended angular value supplied by `renorm_endpoint`. -/
theorem critical_zero_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) (ψ φ : Test (Columns (n+2))) (h : CriticalBranch U s)
    (hw : Solution U F s w 1 D ((n:ℝ)+1) ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (he : v*(1+Real.exp ε)<1) :
    Tendsto (fun t : ℝ => ∫ p, criticalEdge n α ψ φ s w D t p ∂columnsLaw 0 0)
      (𝓝[≤] 1) (𝓝 (criticalRight n α ψ φ s w ((n:ℝ)+1) D v 1)) := by
  have heq : criticalRight n α ψ φ s w ((n:ℝ)+1) D v 1 =
      ∫ p, criticalEdge n α ψ φ s w D 1 p ∂columnsLaw 0 0 := by
    simp only [criticalRight,criticalEdge,Complex.ofReal_one,h.base,renorm_endpoint]
  rw [heq]
  obtain ⟨B,hB,hb⟩ := critical_zero_dom n hα ht h hw hd hv he
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB
    (ae_of_all _ (criticalEdge_limit n ψ φ h hw hv he))
  · exact (near_one h).mono fun _ hu =>
      (criticalEdge_measurable n hα ψ φ hw hd hu).aestronglyMeasurable
  · filter_upwards [hb] with t hbound
    refine ae_of_all _ fun p => ?_
    rw [criticalEdge,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (reject_norm ψ φ p)).trans (hbound p)

end CLRT.ABC

