module

public import CLRT.AngularKernelLaw

@[expose] public section
noncomputable section
open Filter Topology

namespace CLRT.Scale

variable {k : ℕ}

theorem absorb_prefactor (k : ℕ) {η : ℝ} (hη : 0 < η) (τ : ℝ) :
    ∀ᶠ A : ℝ in atTop, (1+A)^(9:ℝ) * envelopeConstant τ 9 0 * A^(k+4) ≤
      Real.exp ((η/16)*A^2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (16/η),
    (Real.tendsto_exp_div_pow_atTop (9+(k+4))).eventually
      (eventually_ge_atTop ((2:ℝ)^9 * envelopeConstant τ 9 0))] with A hA hh he
  have ha := zero_lt_one.trans_le hA
  have hc : 0 ≤ envelopeConstant τ 9 0 := (Real.exp_pos _).le
  have hp := (le_div_iff₀ (pow_pos ha (9+(k+4)))).mp he
  have h₁ : (1+A)^(9:ℝ) ≤ (2*A)^(9:ℕ) := by
    rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hc)
    (pow_nonneg ha.le _)).trans ?_
  refine le_trans (le_trans (le_of_eq ?_) hp) (Real.exp_le_exp.mpr ?_)
  · rw [mul_pow,pow_add]
    ring
  · linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hh) ha.le]

theorem coefficient_bound {η τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hl : ε ≤ 1)
    (hu : ε ≤ η*τ/24) (A : ℝ) :
    ((1+ε)^2-1)*A^2/(2*τ) ≤ (η/16)*A^2 := by
  rw [div_le_iff₀ (by positivity : 0 < 2*τ)]
  have he : (1+ε)^2-1 ≤ η*τ/8 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg A)]

/-- The growth bound used both near zero and along the real interval
in `eq:tiny-interior`. -/
theorem comparison_global (i : Fin k) {η τ K : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2/(2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ w c r : ℂ, ‖1-w‖ ≤ 1+min 1 (η*τ/24) → ‖w‖ ≤ K → ‖c‖ ≤ K → ‖r‖ ≤ K →
        ‖Tavg i A μ w c r‖ ≤ Real.exp ((η/8)*A^2) := by
  let ε := min 1 (η*τ/24)
  have hε : 0 < ε := by unfold ε; positivity
  have hl : ε ≤ 1 := min_le_left _ _
  have hu : ε ≤ η*τ/24 := min_le_right _ _
  filter_upwards [absorb_prefactor k hη τ, J_total i hτ hε hl K, eventually_gt_atTop (0:ℝ)]
    with A hp hj hA
  intro μ hN w c r h₁ hw hc hr
  have h₂ := hj w c r h₁ hw hc hr μ hN Finset.univ
  unfold Tavg
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (derivativeWeight_nonneg i hA μ _)]
  refine h₂.trans ?_
  rw [mul_right_comm _ (Real.exp _)]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr (coefficient_bound hτ hε hl hu A))
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The complex upper bound in the proof of `eq:tiny`. The radius is
independent of the prior, and the estimate holds for either choice of
the root of wc, in fact for any bounded r. -/
theorem comparison_growth (i : Fin k) {η τ K : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hK : 1 ≤ K) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2/(2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ w c r : ℂ, ‖w‖ ≤ 2*h → ‖c‖ ≤ K → ‖r‖ ≤ K →
        ‖Tavg i A μ w c r‖ ≤ Real.exp ((η/8)*A^2) := by
  let ε := min 1 (η*τ/24)
  have hε : 0 < ε := by unfold ε; positivity
  have hl : ε ≤ 1 := min_le_left _ _
  refine ⟨min (η/2) (ε/2), by positivity, ?_⟩
  filter_upwards [comparison_global i (K := K) hη hτ] with A hg
  intro μ hN w c r hw hc hr
  have hw' : ‖w‖ ≤ ε := hw.trans (by linarith [min_le_right (η/2) (ε/2)])
  have h₁ : ‖1-w‖ ≤ 1+ε := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  exact hg μ hN w c r h₁ (hw'.trans (hl.trans hK)) hc hr

end CLRT.Scale
