module

public import CLRT.GainTailCompare

/-! Integrability of the discarded angles at slightly larger exponents. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

variable {u σ δ r R : ℝ}

private theorem keep_measurable (k : ℕ) (v δ R : ℝ) :
    MeasurableSet (gainKeep k v δ R) := by
  have h : Measurable (fun p : (Fin k → ℝ) × ℝ => Q p.1) := by unfold Q colSq; fun_prop
  exact (measurableSet_Ioc.preimage measurable_snd).inter
    ((measurableSet_le measurable_const h).inter
      (measurableSet_le (Real.measurable_exp.comp (measurable_const.mul h)) measurable_snd))

private theorem delta_small (hv : 0 < v) (hδ : 0 < δ) (R : ℝ) :
    ∃ T : ℝ, R ≤ T ∧ ∀ P ≥ T, 2*Real.exp (-δ*P/2) < min v (1/4) := by
  have h : Tendsto (fun P : ℝ => -δ*P/2) atTop atBot := by
    simp_rw [← div_mul_eq_mul_div]
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  have hh := ((Real.tendsto_exp_atBot.comp h).eventually
    (gt_mem_nhds (by positivity : 0 < min v (1/4)/2))).and (eventually_ge_atTop R)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hh
  exact ⟨T,(hT T le_rfl).2,fun P hP => by
    have hl : Real.exp (-δ*P/2) < min v (1/4)/2 := (hT P hP).1
    linarith⟩

private theorem order_exists (hδ : 0 < δ) (ρ : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ρ+2 ≤ δ*m/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(ρ+2)/δ)
  refine ⟨m+1,by omega,?_⟩
  have he := (div_lt_iff₀ hδ).mp hm
  push_cast
  linarith

private theorem tailWeight_nonneg (δ σ : ℝ) (W : Fin k → ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ tailWeight δ σ (W,x) := by
  unfold tailWeight
  split <;> positivity

/-- `eq:tiny-angle`. The discarded region inherits an integrable density with
a larger exponential rate and a more singular power of the angle. -/
theorem realGain_discarded (hw : Rates.feasible C n hα ψ)
    (hv : v ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (hR : 0 < R)
    (hu : u ∈ Ioo (-1:ℝ) 0) (hσ : -1 < σ)
    (hs : ρ-r ≤ δ*(1+2*σ-u)/2)
    (hi : Integrable (realGain ψ (FirstOrder.clrtLevel n hα).1 u r) (gainLaw (n+2) v)) :
    IntegrableOn (realGain ψ (FirstOrder.clrtLevel n hα).1 σ ρ)
      (gainKeep (n+2) v δ R)ᶜ (gainLaw (n+2) v) := by
  let φ := (FirstOrder.clrtLevel n hα).1
  obtain ⟨m,hm,hm'⟩ := order_exists hδ ρ
  obtain ⟨A,hA,hbig⟩ := gain_transfer (C := C) (n := n) (hα := hα) (v := v) hm hm' hu hs
  obtain ⟨T,hRT,hT⟩ := delta_small hv.1 hδ R
  have hT₀ := hR.trans_le hRT
  unfold gainLaw at hi
  have hmass : Integrable (refMass ψ φ v u r) := hi.norm.integral_prod_left
  have hm₁ := tailWeight_integrable hσ δ v (mass_measurable ψ φ v u r) hmass
  have hm₂ := exp_rpow_integrable (n+2) v hσ
  have hb := ((hm₁.const_mul 4).add
    (hm₂.const_mul (((m+1).factorial:ℝ)*Real.exp 1))).const_mul A
  have hb' := hb.add (hm₂.const_mul (T*Real.exp (|ρ+1| *T)))
  refine hb'.integrableOn.mono' (realGain_measurable _ _ _ _).aestronglyMeasurable ?_
  have hr : ∀ᵐ p ∂gainLaw (n+2) v, IntegrableOn
      (fun x => realGain ψ φ u r (p.1,x)) (Ioc 0 v) :=
    Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae
  filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae (gainLaw_mem (n+2) v),
    ae_restrict_mem (keep_measurable (n+2) v δ R).compl] with p hW hx houd
  obtain ⟨W,x⟩ := p
  have hg := gainFactor_bounds hw (W,x) ⟨hx.1,hx.2.trans hv.2.le⟩
  have hx₀ : 0 < x := hx.1
  have hn : 0 ≤ realGain ψ φ σ ρ (W,x) :=
    mul_nonneg (mul_nonneg hg.1 (Real.rpow_nonneg hx₀.le _)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hn]
  by_cases hl : T ≤ Q W
  · have he : x < Real.exp (-δ*Q W) := lt_of_not_ge fun he =>
      houd ⟨hx,hRT.trans hl,he⟩
    exact le_add_of_le_of_nonneg (hbig hw W hW (hT _ hl) x ⟨hx₀,he⟩) (by dsimp only; positivity)
  · refine le_add_of_nonneg_of_le ?_
      (small_gain_bound ⟨Q_nonneg W,(lt_of_not_ge hl).le⟩ hg hx₀)
    have ht := tailWeight_nonneg δ σ W hx₀
    have hm' := mass_nonneg ψ φ v u r W
    simp only [Pi.add_apply]
    positivity

end CLRT.ABC
