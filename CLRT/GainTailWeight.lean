module

public import CLRT.TinyAngle
public import CLRT.ABCGainSide
public import CLRT.AngularMixtureGaussian

/-! Real weighted gains dominated by the complex kernel on the tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

/-- Nonnegative comparison density for the gain side of `eq:ABC`. -/
def realGain (τ φ : Test (Columns k)) (σ ρ : ℝ) (p : (Fin k → ℝ) × ℝ) :=
  gainFactor τ φ p * p.2 ^ σ * Real.exp (ρ * Q p.1)

theorem realGain_measurable (τ φ : Test (Columns k)) (σ ρ : ℝ) :
    Measurable (realGain τ φ σ ρ) := by
  have h := (signedGain_continuous τ φ).measurable
  unfold realGain gainFactor Q colSq
  fun_prop

theorem gainLaw_mem (k : ℕ) (v : ℝ) : ∀ᵐ p ∂gainLaw k v, p.2 ∈ Ioc (0:ℝ) v :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

theorem exp_neg_Q (k : ℕ) : Integrable (fun W : Fin k → ℝ => Real.exp (-Q W)) := by
  let c := (2*Real.pi*1) ^ (-((k:ℝ)/2))
  have hc : 0 < c := by unfold c; positivity
  have hi := (weight_integrable (by norm_num : (0:ℝ) < 1) 0 (0 : Columns k)).const_mul c⁻¹
  refine hi.congr (ae_of_all _ fun W => ?_)
  simp [weight,L,colDot,← mul_assoc,c]
  exact inv_mul_cancel₀ (by positivity)

theorem exp_rpow_integrable (k : ℕ) (v : ℝ) {σ : ℝ} (hs : -1 < σ) :
    Integrable (fun p => Real.exp (-Q p.1) * p.2 ^ σ) (gainLaw k v) :=
  (exp_neg_Q k).mul_prod (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v) hs).1

theorem gainFactor_bounds (hw : Rates.feasible C n hα ψ)
    (p : (Fin (n+2) → ℝ) × ℝ) (hp : p.2 ∈ Ioc (0:ℝ) 1) :
    gainFactor ψ (FirstOrder.clrtLevel n hα).1 p ∈ Icc 0 (Q p.1) := by
  refine ⟨div_nonneg (signedGain_nonneg hw _ _) hp.1.le,(div_le_iff₀ hp.1).mpr ?_⟩
  rw [mul_comm]
  exact (signedGain_le hw p.1 (v := p.2) (Ioc_subset_Icc_self hp)).trans (min_le_left _ _)

theorem norm_gain_eq {τ φ : Test (Columns k)} {p : (Fin k → ℝ) × ℝ}
    (hp : 0 < p.2) (hn : 0 ≤ gainFactor τ φ p) (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (z : ℂ) :
    ‖gainSide τ φ s K p z‖ = gainFactor τ φ p * p.2 ^ (s z).re * ‖K z (Q p.1) p.2‖ := by
  rw [gainSide,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]

/-- Bounded signal region of the comparison density. -/
theorem small_gain_bound {P R G σ ρ x : ℝ} (hP : P ∈ Icc (0:ℝ) R)
    (hG : G ∈ Icc (0:ℝ) P) (hx : 0 < x) :
    G*x^σ*Real.exp (ρ*P) ≤ R*Real.exp (|ρ+1| *R) * (Real.exp (-P)*x^σ) := by
  have h₁ : ρ*P ≤ |ρ+1| *R + (-P) := by
    have h := mul_le_mul (le_abs_self (ρ+1)) hP.2 hP.1 (abs_nonneg _)
    linarith
  have hR : 0 ≤ R := hP.1.trans hP.2
  have h₀ := hG.1
  have h := mul_le_mul (mul_le_mul_of_nonneg_right (hG.2.trans hP.2)
    (Real.rpow_nonneg hx.le σ)) (Real.exp_le_exp.mpr h₁) (Real.exp_pos _).le (by positivity)
  rw [Real.exp_add] at h
  exact h.trans_eq (by ring)

/-- Any smaller exponential rate is integrable for the real weighted gain. -/
theorem Profile.realGain_integrable (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hw : Rates.feasible C n hα ψ)
    (hi : Integrable (fun p => gainSide ψ (FirstOrder.clrtLevel n hα).1 s K p t)
      (gainLaw (n+2) v)) (hρ : ρ < (f t).re) :
    Integrable (realGain ψ (FirstOrder.clrtLevel n hα).1 (s t).re ρ) (gainLaw (n+2) v) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((h.eventually_lower ht hρ).and (eventually_ge_atTop 0))
  have hr := (hR R le_rfl).2
  have hs := exp_rpow_integrable (n+2) v (h.strip_s _ ht).1
  refine (hi.norm.add (hs.const_mul (R*Real.exp (|ρ+1| *R)))).mono'
    (realGain_measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [gainLaw_mem (n+2) v] with p hp
  have hg := gainFactor_bounds hw p ⟨hp.1,hp.2.trans h.angle.2.le⟩
  have hh := mul_nonneg hg.1 (Real.rpow_nonneg hp.1.le (s t).re)
  rw [realGain, Real.norm_of_nonneg (mul_nonneg hh (Real.exp_pos _).le)]
  by_cases hu : R ≤ Q p.1
  · refine le_add_of_le_of_nonneg ?_ ?_
    · dsimp only
      rw [norm_gain_eq hp.1 hg.1]
      exact mul_le_mul_of_nonneg_left ((hR _ hu).1 _ (Ioc_subset_Icc_self hp)) hh
    · exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hp.1.le _))
  · exact le_add_of_nonneg_of_le (norm_nonneg _)
      (small_gain_bound ⟨Q_nonneg _,(lt_of_not_ge hu).le⟩ hg hp.1)

end CLRT.ABC
