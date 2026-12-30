module

public import CLRT.ArcSetRelative

/-! The above-threshold implication of the Fisher bound and invariant reserve.
These two inputs of Theorem 3 remain explicit hypotheses in this module. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

variable {w : Fin (n+2) → ℝ} {τ : Test (Columns (n+2))}

private theorem scaled_core {R : ℝ} (hR : 0 < R) (F : ℝ → ℝ → ℝ) :
    R * (∫ t in core, F (R*Real.sin t) (R*Real.cos t)) =
      ∫ a, F a (R*Real.sqrt (1-(a/R)^2)) * density (a/R) := by
  rw [core_integral]
  have h := Measure.integral_comp_div
    (fun x : ℝ => F (R*x) (R*Real.sqrt (1-x^2)) * density x) R
  simpa only [mul_div_cancel₀ _ hR.ne',abs_of_pos hR,smul_eq_mul] using h.symm

private theorem core_upper {R K γ : ℝ} {F : ℝ → ℝ → ℝ} (hR : 0 < R) (hK : 0 < K)
    (hγ : 0 < γ) (hn : ∀ a b, 0 ≤ F a b)
    (hb : ∀ a b : ℝ, a^2+b^2 = R^2 → |a| ≤ R/2 →
      F a b ≤ K/R^4*Real.exp (-γ*a^2)) :
    (∫ t in core, F (R*Real.sin t) (R*Real.cos t)) ≤
      (2*K*(∫ a : ℝ, Real.exp (-γ*a^2)))/R^5 := by
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [scaled_core hR]
  have he : R * (2*K*(∫ a : ℝ, Real.exp (-γ*a^2))/R^5) =
      ∫ a : ℝ, (2*K/R^4)*Real.exp (-γ*a^2) := by
    rw [integral_const_mul]
    field_simp
  rw [he]
  refine integral_mono_of_nonneg (ae_of_all _ fun a =>
    mul_nonneg (hn _ _) (density_local.bounded _).1)
    ((integrable_exp_neg_mul_sq hγ).const_mul _) (ae_of_all _ fun a => ?_)
  dsimp only
  by_cases hx : a/R ∈ localBand
  · have ha : |a| ≤ R/2 := by
      have h := abs_le.mpr (show -(1/2:ℝ) ≤ a/R ∧ a/R ≤ 1/2 from hx)
      rw [abs_div,abs_of_pos hR,div_le_iff₀ hR] at h
      linarith
    have ht : 0 ≤ 1-(a/R)^2 := by nlinarith [hx.1,hx.2]
    have hs : a^2+(R*Real.sqrt (1-(a/R)^2))^2 = R^2 := by
      rw [mul_pow,Real.sq_sqrt ht]
      field_simp
      ring
    exact (mul_le_mul (hb _ _ hs ha) (density_local.bounded _).2
      (density_local.bounded _).1 (by positivity)).trans_eq (by ring)
  · rw [density,indicator_of_notMem hx, mul_zero]
    positivity

private theorem outer_small {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) :
    ∀ᶠ R : ℝ in atTop, K*Real.exp (-(γ/4)*R^2) ≤ 1/R^5 := by
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
    (tendsto_id.const_mul_atTop (show 0 < γ/4 by positivity))).const_mul (K/(γ/4)^5)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with R h hR
  have hp := zero_lt_one.trans_le hR
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h.le
  dsimp only [Function.comp_apply,id_eq]
  have he : -(γ/4)*R^2 ≤ -(γ/4*R) := by
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) hγ.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr he) hK) (by positivity)).trans_eq ?_
  field_simp

theorem core_lower {R d : ℝ} {F : ℝ → ℝ → ℝ} (hR : 4 ≤ R)
    (hn : ∀ a b, 0 ≤ F a b) (hc : Continuous (Function.uncurry F))
    (hb : ∀ a b : ℝ, a^2+b^2 = R^2 → a ∈ Icc (1:ℝ) 2 → 0 ≤ b → d/R^4 ≤ F a b) :
    d/R^5 ≤ ∫ t in core, F (R*Real.sin t) (R*Real.cos t) := by
  let f := fun x : ℝ => F (R*x) (R*Real.sqrt (1-x^2))*density x
  have hp : 0 < R := by linarith
  let I := Icc (1/R) (2/R)
  have hf : Integrable f := by
    let K := fun x : ℝ => F (R*x) (R*Real.sqrt (1-x^2))
    have hk : Continuous K := hc.comp
      (show Continuous (fun x : ℝ => (R*x,R*Real.sqrt (1-x^2))) by fun_prop)
    have he : f = localBand.indicator (fun x => K x*(Real.sqrt (1-x^2))⁻¹) := by
      funext x
      by_cases hx : x ∈ localBand <;> simp [hx,f,density,K,indicator]
    rw [he,integrable_indicator_iff (show MeasurableSet localBand from measurableSet_Icc)]
    apply ContinuousOn.integrableOn_Icc
    refine hk.continuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
    intro x hx
    exact (lt_of_lt_of_le (by norm_num) (show (1:ℝ)/2 ≤ Real.sqrt (1-x^2) by
      apply (Real.le_sqrt (by norm_num) (by nlinarith [hx.1,hx.2])).mpr
      nlinarith [hx.1,hx.2])).ne'
  rw [core_integral]
  refine le_trans ?_ (setIntegral_le_integral (s := I) hf
    (ae_of_all _ fun x => mul_nonneg (hn _ _) (density_local.bounded x).1))
  have hi : IntegrableOn (fun _ : ℝ => d/R^4) I := continuous_const.integrableOn_Icc
  refine le_trans ?_ (setIntegral_mono_on hi hf.integrableOn measurableSet_Icc ?_)
  · rw [setIntegral_const,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right (by norm_num) hp.le)),smul_eq_mul]
    exact le_of_eq (by field_simp; ring)
  intro x hx
  have hx' : R*x ∈ Icc (1:ℝ) 2 := by
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hp).mp hx.1,(le_div_iff₀ hp).mp hx.2⟩
  have h₀ : 0 ≤ x := (by positivity : 0 ≤ 1/R).trans hx.1
  have h₁ : x ≤ 1/2 := hx.2.trans ((div_le_iff₀ hp).mpr (by linarith))
  have h₂ : 0 ≤ 1-x^2 := by nlinarith
  have he : (R*x)^2+(R*Real.sqrt (1-x^2))^2 = R^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt h₂]
    ring
  refine (hb _ _ he hx' (by positivity)).trans (le_mul_of_one_le_right (hn _ _) ?_)
  rw [density,indicator_of_mem (show x ∈ localBand from ⟨by linarith,h₁⟩)]
  exact one_le_inv₀ (by exact Real.sqrt_pos.mpr (by nlinarith)) |>.mpr
    (Real.sqrt_le_one.mpr (by nlinarith))

def Gain (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (τ : Test (Columns (n+2))) (w : Fin (n+2) → ℝ) (a b : ℝ) :=
  gain (columnsLaw (a • w) (b • w)) τ (clrtLevel n hα).1

/-- Explicit remaining pointwise inputs in `sec:arcproof`. The first
is the consequence of `eq:fisher` at the constant function, and the
second is the restriction of `eq:reserve` to the indicated band. -/
structure HighInputs (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop where
  fisher : ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ᶠ R : ℝ in atTop,
    ∀ χ, Rule C n hα χ → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ a b : ℝ, a^2+b^2 = R^2 → |a| ≤ R/2 → Gain n hα χ u a b ≤ K/R^4*Real.exp (-γ*a^2)
  reserve : ∃ χ, Rule C n hα χ ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ R : ℝ in atTop,
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ a b : ℝ, a^2+b^2 = R^2 → a ∈ Icc (1:ℝ) 2 → 0 ≤ b → d/R^4 ≤ Gain n hα χ u a b

theorem center_reduction (hr : Rule C n hα τ) (R : ℝ) (hw : colSq w = 1)
    (hv : v.1^2+v.2^2 = 1) :
    reduction (clrtLevel n hα).1 τ R w v =
      (∫ t in core, Gain n hα τ w (R*Real.sin t) (R*Real.cos t)) +
      ∫ t in coreᶜ ∩ angles, Gain n hα τ w (R*Real.sin t) (R*Real.cos t) := by
  rw [reduction_center (self C n hα).binary hr.binary (self C n hα).invariant hr.invariant R hw hv,
    core_integral]
  have ht := (gain_continuous (clrtLevel n hα).1 τ w).comp
    (show Continuous (fun t => (R*Real.sin t,R*Real.cos t)) by fun_prop)
  exact centered_split (F := Gain n hα τ w) R ht

/-- Conditional above-threshold reduction and attainment by a fixed rule. -/
theorem above (h : HighInputs C n hα) :
    ∃ χ, Rule C n hα χ ∧ ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      ∀ w : Fin (n+2) → ℝ, colSq w = 1 → ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
        d/R^5 ≤ reduction (clrtLevel n hα).1 χ R w v ∧
        reduction (clrtLevel n hα).1 χ R w v ≤ best C n hα reduction R w v ∧
        best C n hα reduction R w v ≤ M/R^5 := by
  obtain ⟨K,γ,hK,hγ,hu⟩ := h.fisher
  obtain ⟨χ,hr,d,hd,hℓ⟩ := h.reserve
  obtain ⟨A,g,hA,hg,ha⟩ := miss_bound (n+1) hα
  let B := 2*K*(∫ a : ℝ, Real.exp (-γ*a^2))
  have hB : 0 ≤ B := mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨χ,hr,d,B+1,hd,by positivity,?_⟩
  have ht := outer_small (K := A*volume.real (coreᶜ ∩ angles))
    (mul_nonneg hA.le measureReal_nonneg) hg
  filter_upwards [hu,hℓ,ht,eventually_ge_atTop (4:ℝ)] with R hR hl htail hbig
  intro w hw v hv
  have hp : 0 < R := by linarith
  constructor
  · rw [center_reduction hr R hw hv]
    exact le_add_of_le_of_nonneg
      (core_lower hbig (fun a b => feasible_nonneg hr.feasible a b w hw)
        (gain_continuous _ _ _) (hl w hw))
      (integral_nonneg fun _ => feasible_nonneg hr.feasible _ _ _ hw)
  · refine best_bounds hr ?_
    intro τ hτ
    rw [center_reduction hτ R hw hv,add_div]
    refine add_le_add (core_upper hp hK hγ (fun a b => feasible_nonneg hτ.feasible a b w hw)
      (hR τ hτ w hw)) ?_
    have hb (a b : ℝ) : ‖Gain n hα τ w a b‖ ≤ A*Real.exp (-g*a^2) := by
      have hn : 0 ≤ Gain n hα τ w a b := feasible_nonneg hτ.feasible _ _ w hw
      rw [Real.norm_of_nonneg hn]
      refine le_trans ?_ (ha a b w hw)
      exact sub_le_sub (sub_nonneg.mp (missAt_mem τ (a,b) w).1) le_rfl
    exact (Real.le_norm_self _).trans ((outer_bound R hA.le hg hb).trans htail)

/-- Conditional relative rate in `sec:arcproof`. -/
theorem relative_above (h : HighInputs C n hα) (hw : colSq w = 1)
    (hv : v.1^2+v.2^2 = 1) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      best C n hα reduction R w v / expected (clrtLevel n hα).1 R w v ∈ Icc (d/R^4) (M/R^4) := by
  obtain ⟨_,_,d,M,hd,hM,hb⟩ := above h
  have hz := (zStar_spec hα).1
  refine ⟨d/(3*zStar hα),M/zStar hα,by positivity,by positivity,?_⟩
  have hl := clrt_limit n hα hw hv
  filter_upwards [hb,eventually_gt_atTop (0:ℝ),
    hl.eventually (lt_mem_nhds (by linarith : zStar hα < 2*zStar hα)),
    hl.eventually (gt_mem_nhds (by linarith : 2*zStar hα < 3*zStar hα))] with R hB hR h₁ h₂
  obtain ⟨ha,ha',hc⟩ := hB w hw v hv
  have hq : 0 < expected (clrtLevel n hα).1 R w v := pos_of_mul_pos_right (hz.trans h₁) hR.le
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (ha.trans ha') hq.le)
    field_simp
    linarith
  · refine (div_le_div_of_nonneg_right hc hq.le).trans ?_
    field_simp
    linarith

end CLRT.Arc

