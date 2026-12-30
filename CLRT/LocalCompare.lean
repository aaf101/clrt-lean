module

public import CLRT.Swap
public import CLRT.Dichotomy
public import CLRT.BoundedKernelDef

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT

/-- `eq:objective`. The mixture evaluated at one reduced observation. -/
def mixAt (n : ℕ) (ρ : FinitePrior Alt) (p : Data) : ℝ :=
  ∑ i, ρ.weight i * Bdiff (sphereF (0 : Fin (n+2))) i p

/-- The L¹ element in H has the pointwise representative used for
the two-box comparisons in `eq:swap`. -/
theorem mixAt_ae (n : ℕ) (ρ : FinitePrior Alt) :
    let W : Lp ℝ 1 (centralData (n+2)) :=
      ∑ i, ρ.weight i • (kernel_conditions (0 : Fin (n+2))).weights i
    ⇑W =ᵐ[centralData (n+2)] mixAt n ρ := by
  intro W
  let h := kernel_conditions (0 : Fin (n+2))
  have he (i : ρ.indices) : ⇑(ρ.weight i • h.weights i) =ᵐ[centralData (n+2)]
      fun p => ρ.weight i * Bdiff (sphereF (0 : Fin (n+2))) i p := by
    filter_upwards [Lp.coeFn_smul (ρ.weight i) (h.weights i),
      (h.integrable i).coeFn_toL1] with p hp hi
    rw [hp, Pi.smul_apply, smul_eq_mul, KernelConditions.weights, hi]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ρ.weight i • h.weights i),
    ae_all_iff.mpr he] with p hp hi
  unfold W mixAt
  rw [hp, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hi i

theorem integral_extKernel_prior (n : ℕ) (ρ : FinitePrior Alt) (p : Data)
    (hq : 0 < p.1.1) (hd : 0 ≤ p.2) :
    (∫ x, extKernel n p x ∂(Scale.prior ρ : Measure Scale.Quadrant)) = mixAt n ρ p := by
  rw [Scale.prior_integral]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (ρ.weight i * ·) (extKernel_embed n p i hq hd)

/-- `eq:swap`. A pointwise gap on the support of the transfers gives
a lower bound on the very same objective used by Lemma 1. -/
theorem swap_gap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ξ τ : ℝ) (ρ : FinitePrior Alt)
    (S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα))
    {s t : ℝ} (hs : ∀ p, S.add.reject p ≠ 0 → s ≤ mixAt n ρ p)
    (ht : ∀ p, S.remove.reject p ≠ 0 → mixAt n ρ p ≤ t) :
    (∫ p, S.add.reject p ∂centralData (n+2)) * (s-t) ≤
      dualRatio n hα ξ τ ρ * Scale.Z τ ρ := by
  let P := centralData (n+2)
  let B := (kernel_conditions (0 : Fin (n+2))).weights
  let W : Lp ℝ 1 P := ∑ i, ρ.weight i • B i
  have hw := (Lp.memLp W).integrable le_rfl
  have he : (∫ p, S.add.reject p ∂P) = ∫ p, S.remove.reject p ∂P := by
    simpa only [preimage_univ, Measure.restrict_univ] using S.balance univ MeasurableSet.univ
  have hl : (∫ p, S.add.reject p ∂P) * s ≤ ∫ p, S.add.reject p * W p ∂P := by
    rw [← integral_mul_const]
    apply integral_mono_ae ((S.add.integrable _).mul_const _) (S.add.mul_integrable hw)
    filter_upwards [mixAt_ae n ρ] with p hp
    change W p = mixAt n ρ p at hp
    by_cases h : S.add.reject p = 0
    · rw [h, zero_mul, zero_mul]
    rw [hp]
    exact mul_le_mul_of_nonneg_left (hs p h) (S.add.bounds p).1
  have hr : (∫ p, S.remove.reject p * W p ∂P) ≤ (∫ p, S.remove.reject p ∂P) * t := by
    rw [← integral_mul_const]
    apply integral_mono_ae (S.remove.mul_integrable hw) ((S.remove.integrable _).mul_const _)
    filter_upwards [mixAt_ae n ρ] with p hp
    change W p = mixAt n ρ p at hp
    by_cases h : S.remove.reject p = 0
    · rw [h, zero_mul, zero_mul]
    rw [hp]
    exact mul_le_mul_of_nonneg_left (ht p h) (S.remove.bounds p).1
  rw [← he] at hr
  rw [mul_sub]
  apply (sub_le_sub hl hr).trans
  have hf := calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ)
  exact (S.upper hf B ρ).trans_eq (div_mul_cancel₀ _ (Scale.Z_pos τ ρ).ne').symm

/-- `sec:escape`. When normalizers stay bounded, a fixed positive-mass
swap cannot see a fixed positive gap along a vanishing sequence. -/
theorem no_fixed_gap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {ξ τ C : ℝ}
    {μ : ℕ → FinitePrior Alt} (hb : ∀ j, Scale.Z τ (μ j) ≤ C)
    (hv : Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0))
    (S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα))
    (hm : 0 < ∫ p, S.add.reject p ∂centralData (n+2))
    {s t : ℝ} (hg : t < s)
    (hs : ∀ᶠ j in atTop, ∀ p, S.add.reject p ≠ 0 → s ≤ mixAt n (μ j) p)
    (ht : ∀ᶠ j in atTop, ∀ p, S.remove.reject p ≠ 0 → mixAt n (μ j) p ≤ t) : False := by
  have hp := mul_pos hm (sub_pos.mpr hg)
  have hlim := hv.abs.mul_const C
  rw [abs_zero, zero_mul] at hlim
  obtain ⟨j, ha, hr, hlt⟩ := (hs.and (ht.and (hlim.eventually (gt_mem_nhds hp)))).exists
  exact (not_lt.mpr ((swap_gap n hα ξ τ (μ j) S ha hr).trans
    (mul_le_mul (le_abs_self _) (hb j) (Scale.Z_pos _ _).le (abs_nonneg _)))) hlt

/-- `sec:escape`. Joint convergence yields a common neighborhood
for all sufficiently late priors. -/
theorem local_mixture (n : ℕ) (μ : ℕ → FinitePrior Alt) {p : Data} (hq : 0 < p.1.1)
    (hd : 0 < p.2) {L : ℝ}
    (hc : Tendsto (fun y : ℕ × Data =>
      ∫ x, extKernel n y.2 x ∂(Scale.prior (μ y.1) : Measure Scale.Quadrant))
        (atTop ×ˢ 𝓝 p) (𝓝 L)) :
    Tendsto (fun y : ℕ × Data => mixAt n (μ y.1) y.2) (atTop ×ˢ 𝓝 p) (𝓝 L) := by
  apply hc.congr'
  have ha : ∀ᶠ y : Data in 𝓝 p, 0 < y.1.1 :=
    (continuous_fst.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hq)
  have hb : ∀ᶠ y : Data in 𝓝 p, 0 < y.2 := continuous_snd.continuousAt.eventually (lt_mem_nhds hd)
  filter_upwards [(ha.and hb).prod_inr (atTop : Filter ℕ)] with y hy
  exact integral_extKernel_prior _ _ _ hy.1 hy.2.le

end CLRT
