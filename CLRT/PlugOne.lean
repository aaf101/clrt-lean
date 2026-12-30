module

public import CLRT.Estimated
public import CLRT.Decision
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One instrument with estimated covariance

Appendix `sec:plugone`. Polynomial approximation of functions of
exp(−‖X‖²) suffices for the part of Laplace uniqueness used in the proof.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.PlugOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem weighted_polynomial {g x : Ω → ℝ} (hi : Integrable g P)
    (hm : Measurable x) (hx : ∀ ω, x ω ∈ Icc (0:ℝ) 1)
    (ht : ∀ n : ℕ, (∫ ω, x ω ^ n * g ω ∂P) = 0) (p : Polynomial ℝ) :
    Integrable (fun ω => p.eval (x ω) * g ω) P ∧
    (∫ ω, p.eval (x ω) * g ω ∂P) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, zero_add]⟩
  | monomial n a =>
    simp only [Polynomial.eval_monomial, mul_assoc]
    have h : Integrable (fun ω => x ω ^ n * g ω) P := by
      apply hi.bdd_mul (c := 1) (hm.pow_const n).aestronglyMeasurable
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx ω).1 _)]
      exact pow_le_one₀ (hx ω).1 (hx ω).2
    exact ⟨h.const_mul a, by rw [integral_const_mul, ht, mul_zero]⟩

private theorem weighted_continuous {g x : Ω → ℝ} (hi : Integrable g P)
    (hb : ∀ ω, |g ω| ≤ 1) (hm : Measurable x) (hx : ∀ ω, x ω ∈ Icc (0:ℝ) 1)
    (ht : ∀ n : ℕ, (∫ ω, x ω ^ n * g ω ∂P) = 0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ ω, f (x ω) * g ω ∂P) = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hf.continuousOn
  have hi' : Integrable (fun ω => f (x ω) * g ω) P :=
    hi.bdd_mul (c := M) (hf.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun ω => hM _ (hx ω))
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  obtain ⟨hip, hpt⟩ := weighted_polynomial hi hm hx ht p
  have bound : ∀ᵐ ω ∂P, ‖p.eval (x ω) * g ω - f (x ω) * g ω‖ ≤ ε := by
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb ω)).trans (hp _ (hx ω)).le
  have h := norm_integral_le_of_norm_le_const bound
  rw [integral_sub hip hi', hpt, zero_sub, norm_neg, probReal_univ, mul_one] at h
  rwa [zero_add]

private theorem truncated_identity (r T : ℝ) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    Real.sqrt (-Real.log (max (Real.exp (-(r^2))) (Real.exp (-(T^2))))) = min r T := by
  rcases le_total r T with h | h
  · rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg ((sq_le_sq₀ hr hT).mpr h))),
      Real.log_exp, neg_neg, Real.sqrt_sq hr, min_eq_left h]
  · rw [max_eq_right (Real.exp_le_exp.mpr (neg_le_neg ((sq_le_sq₀ hT hr).mpr h))),
      Real.log_exp, neg_neg, Real.sqrt_sq hT, min_eq_right h]

/-- Appendix `sec:plugone`. Ties for the integer radial tilts imply ties
for every continuous increasing nonnegative integrable radial weight.
This is the uniqueness implication needed at the moving cutoff. -/
theorem radial_uniqueness {R g : Ω → ℝ} (hr : Measurable R) (hr0 : ∀ ω, 0 ≤ R ω)
    (hi : Integrable g P) (hb : ∀ ω, |g ω| ≤ 1)
    (ht : ∀ n : ℕ, (∫ ω, Real.exp (-(R ω ^ 2)) ^ n * g ω ∂P) = 0)
    {F : ℝ → ℝ} (hc : Continuous F) (hm : MonotoneOn F (Ici 0))
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ F t) (hf : Integrable (fun ω => F (R ω)) P) :
    (∫ ω, F (R ω) * g ω ∂P) = 0 := by
  let X := fun ω => Real.exp (-(R ω ^ 2))
  have hX : Measurable X := by unfold X; fun_prop
  have hx : ∀ ω, X ω ∈ Icc (0:ℝ) 1 :=
    fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  let W := fun (n : ℕ) (ω : Ω) => F (min (R ω) n) * g ω
  have hw (n : ℕ) : (∫ ω, W n ω ∂P) = 0 := by
    let f := fun x : ℝ => F (Real.sqrt (-Real.log (max x (Real.exp (-((n:ℝ)^2))))))
    have hlog : Continuous (fun x : ℝ => Real.log (max x (Real.exp (-((n:ℝ)^2))))) :=
      (continuous_id.max continuous_const).log
        (fun _ => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne')
    have hfc : Continuous f := hc.comp (Real.continuous_sqrt.comp hlog.neg)
    have h := weighted_continuous hi hb hX hx ht hfc
    have he (ω : Ω) : f (X ω) = F (min (R ω) n) :=
      congrArg F (truncated_identity _ _ (hr0 ω) (Nat.cast_nonneg n))
    simpa only [he, W] using h
  have hlim : Tendsto (fun n => ∫ ω, W n ω ∂P) atTop (𝓝 (∫ ω, F (R ω) * g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => F (R ω)) ?_ hf ?_ ?_
    · intro n
      exact (hc.measurable.comp (hr.min measurable_const)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · intro n
      apply ae_of_all
      intro ω
      have hn := le_min (hr0 ω) (Nat.cast_nonneg n)
      unfold W
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _ hn)]
      exact (mul_le_of_le_one_right (hp _ hn) (hb ω)).trans (hm hn (hr0 ω) (min_le_left _ _))
    · apply ae_of_all
      intro ω
      apply Filter.EventuallyEq.tendsto
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (R ω)] with n hn
      exact congrArg (fun t => F t * g ω) (min_eq_left hn)
  exact tendsto_nhds_unique hlim (show Tendsto (fun n => ∫ ω, W n ω ∂P) atTop (𝓝 0) by
    simp only [hw]; exact tendsto_const_nhds)

omit [IsProbabilityMeasure P] in
/-- Appendix `sec:plugone`. Here t is the relative precision. Taking
t = 1+2n recovers the integer tilts used for radial uniqueness. -/
theorem integer_tilts {R g : Ω → ℝ}
    (ht : ∀ t : ℝ, 0 < t → (∫ ω, Real.exp ((1-t)/2 * R ω ^ 2) * g ω ∂P) = 0)
    (n : ℕ) : (∫ ω, Real.exp (-(R ω ^ 2)) ^ n * g ω ∂P) = 0 := by
  have h := ht (1+2*(n:ℝ)) (by positivity)
  have he (ω : Ω) : Real.exp (-(R ω ^ 2)) ^ n =
      Real.exp ((1-(1+2*(n:ℝ)))/2 * R ω ^ 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp_rw [he]
  exact h

/-- Appendix `sec:plugone`. Equal-mixture likelihood ratio at projected value z. -/
def LR (h σ z : ℝ) := Real.exp (-(h^2)/(2*σ^2)) * Real.cosh (h*z/σ^2)

private theorem LR_lt {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) (x y : ℝ) :
    LR h σ x < LR h σ y ↔ |x| < |y| := by
  unfold LR
  rw [mul_lt_mul_iff_right₀ (Real.exp_pos _), Real.cosh_lt_cosh, abs_div, abs_div,
    abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (pow_pos hσ 2),
    div_lt_div_iff_of_pos_right (pow_pos hσ 2), mul_lt_mul_iff_right₀ hh]

private theorem sign_test {h σ z t y : ℝ} (hh : 0 < h) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hy : y ∈ Icc (0:ℝ) 1) (hne : |z| ≠ t) :
    let d := (if t < |z| then (1:ℝ) else 0) - y
    0 ≤ (LR h σ z - LR h σ t) * d ∧ LR h σ z ≠ LR h σ t := by
  intro d
  rcases lt_or_gt_of_ne hne with hz | hz
  · have hl := (LR_lt hh hσ z t).mpr (by rwa [abs_of_nonneg ht])
    have hd : d ≤ 0 := by simpa [d, not_lt.mpr hz.le] using hy.1
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) hd, hl.ne⟩
  · have hl := (LR_lt hh hσ t z).mpr (by rwa [abs_of_nonneg ht])
    have hd : 0 ≤ d := by simpa [d, hz] using hy.2
    exact ⟨mul_nonneg (sub_nonneg.mpr hl.le) hd, hl.ne'⟩

private theorem threshold_tie {h σ c : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hc : 0 ≤ c)
    {R g : Ω → ℝ} (hr : Measurable R) (hr0 : ∀ ω, 0 ≤ R ω)
    (hi : Integrable g P) (hb : ∀ ω, |g ω| ≤ 1)
    (ht : ∀ t : ℝ, 0 < t → (∫ ω, Real.exp ((1-t)/2 * R ω ^ 2) * g ω ∂P) = 0)
    (hcut : Integrable (fun ω => LR h σ (c * R ω)) P) :
    (∫ ω, LR h σ (c * R ω) * g ω ∂P) = 0 := by
  let F := fun t : ℝ => LR h σ (c*t)
  have hmono : MonotoneOn F (Ici 0) := by
    intro x hx y hy hxy
    apply le_of_not_gt
    intro hgt
    have hlt := (LR_lt hh hσ _ _).mp hgt
    rw [abs_of_nonneg (mul_nonneg hc hy), abs_of_nonneg (mul_nonneg hc hx)] at hlt
    exact (mul_le_mul_of_nonneg_left hxy hc).not_gt hlt
  have hfc : Continuous F := by unfold F LR; fun_prop
  exact radial_uniqueness hr hr0 hi hb (integer_tilts ht) hfc hmono
    (fun _ _ => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le) hcut

/-- Appendix `sec:plugone`, comparison for `thm:estimated` at k = 1.
R = ‖X‖, Z = u'X, and c is the angular cutoff. With equality of null
power at every relative precision, any competitor that also weakly
improves the opposite-shift mixture coincides with the plug-in rule. -/
theorem moving_cutoff_unique {h σ c : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hc : 0 ≤ c)
    (R Z : Ω → ℝ) (hr : Measurable R) (hr0 : ∀ ω, 0 ≤ R ω)
    (φ ψ : Test Ω) (hφ : ∀ ω, φ.reject ω = if c * R ω < |Z ω| then 1 else 0)
    (hne : ∀ᵐ ω ∂P, |Z ω| ≠ c * R ω)
    (hLR : Integrable (fun ω => LR h σ (Z ω)) P)
    (hcut : Integrable (fun ω => LR h σ (c * R ω)) P)
    (ht : ∀ t : ℝ, 0 < t → (∫ ω, Real.exp ((1-t)/2 * R ω ^ 2) *
      (φ.reject ω - ψ.reject ω) ∂P) = 0)
    (hmix : (∫ ω, LR h σ (Z ω) * (φ.reject ω - ψ.reject ω) ∂P) ≤ 0) :
    ψ.reject =ᵐ[P] φ.reject := by
  let g := fun ω => φ.reject ω - ψ.reject ω
  have hi : Integrable g P := (φ.integrable P).sub (ψ.integrable P)
  have hb (ω : Ω) : |g ω| ≤ 1 := by
    unfold g
    have ha := φ.bounds ω
    have hd := ψ.bounds ω
    rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2, hd.1, hd.2]
  have hbn : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 :=
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω
  let D := fun ω => LR h σ (Z ω) * g ω - LR h σ (c * R ω) * g ω
  have hD : Integrable D P :=
    (hLR.mul_bdd hi.aestronglyMeasurable hbn).sub (hcut.mul_bdd hi.aestronglyMeasurable hbn)
  have hs : ∀ᵐ ω ∂P, 0 ≤ D ω ∧ LR h σ (Z ω) ≠ LR h σ (c * R ω) := by
    filter_upwards [hne] with ω hω
    unfold D g
    rw [← sub_mul, hφ]
    exact sign_test hh hσ (mul_nonneg hc (hr0 ω)) (ψ.bounds ω) hω
  have hn : 0 ≤ᵐ[P] D := hs.mono fun _ h => h.1
  have hz : (∫ ω, D ω ∂P) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    unfold D
    rw [integral_sub (hLR.mul_bdd hi.aestronglyMeasurable hbn)
      (hcut.mul_bdd hi.aestronglyMeasurable hbn),
      threshold_tie hh hσ hc hr hr0 hi hb ht hcut, sub_zero]
    exact hmix
  filter_upwards [hs, (integral_eq_zero_iff_of_nonneg_ae hn hD).mp hz] with ω hω he
  change LR h σ (Z ω) * g ω - LR h σ (c * R ω) * g ω = 0 at he
  rw [← sub_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hω.2))).symm

/-- Appendix `sec:plugone`. Decision-theoretic reduction of admissibility
to the null scale and opposite-shift identities. The auxiliary coordinate
in E includes the first stage and covariance. P is the reference null at
unit variance for X. The proof allows all measurable randomized tests. -/
theorem admissible_of_scale_and_mixture {E : Type*} (Q : ℝ × E → Measure Ω)
    (β₀ : ℝ) (φ : Test Ω) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (R Z : Ω → ℝ) (hr : Measurable R) (hr0 : ∀ ω, 0 ≤ R ω)
    (hφ : ∀ ω, φ.reject ω = if c * R ω < |Z ω| then 1 else 0)
    (hne : ∀ᵐ ω ∂P, |Z ω| ≠ c * R ω)
    (hac : ∀ θ, Q θ ≪ P)
    (hcont : ∀ (τ : Test Ω) (w : E), ContinuousAt (fun β => power Q τ (β,w)) β₀)
    (hscale : ∀ t : ℝ, 0 < t → ∃ (w : E) (K : ℝ), 0 < K ∧
      Integrable (fun ω => Real.exp ((1-t)/2 * R ω ^ 2)) P ∧
      ∀ τ : Test Ω, power Q τ (β₀,w) =
        K * ∫ ω, Real.exp ((1-t)/2 * R ω ^ 2) * τ.reject ω ∂P)
    (hLR : Integrable (fun ω => LR h 1 (Z ω)) P)
    (hcut : Integrable (fun ω => LR h 1 (c * R ω)) P)
    (hmix : ∃ θ₁ θ₂ : ℝ × E, θ₁.1 ≠ β₀ ∧ θ₂.1 ≠ β₀ ∧
      ∀ τ : Test Ω, (power Q τ θ₁ + power Q τ θ₂)/2 =
        ∫ ω, LR h 1 (Z ω) * τ.reject ω ∂P) :
    Admissible Q (fun θ => θ.1 = β₀) φ := by
  apply admissible_of_power_eq
  intro ψ hw θ
  obtain ⟨hn, ha⟩ := (weaklyImproves_iff Q _ ψ φ).mp hw
  have htie (w : E) : power Q ψ (β₀,w) = power Q φ (β₀,w) := by
    refine le_antisymm (hn _ rfl) ?_
    exact le_of_tendsto_of_tendsto
      ((hcont φ w).continuousWithinAt (s := {β₀}ᶜ))
      ((hcont ψ w).continuousWithinAt (s := {β₀}ᶜ))
      (eventually_mem_nhdsWithin.mono fun β hβ => ha (β,w) hβ)
  have hint (τ : Test Ω) {f : Ω → ℝ} (hf : Integrable f P) :
      Integrable (fun ω => f ω * τ.reject ω) P := by
    apply hf.mul_bdd (c := 1) τ.measurable.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (τ.bounds ω).1]
      exact (τ.bounds ω).2
  suffices he : ψ.reject =ᵐ[P] φ.reject from integral_congr_ae ((hac θ).ae_le he)
  refine moving_cutoff_unique hh zero_lt_one hc R Z hr hr0 φ ψ hφ hne hLR hcut ?_ ?_
  · intro t ht
    obtain ⟨w, K, hK, hi, hw'⟩ := hscale t ht
    have he := htie w
    rw [hw' ψ, hw' φ] at he
    simp_rw [mul_sub]
    rw [integral_sub (hint φ hi) (hint ψ hi)]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hK.ne' he).symm
  · obtain ⟨θ₁, θ₂, h₁, h₂, hM⟩ := hmix
    simp_rw [mul_sub]
    rw [integral_sub (hint φ hLR) (hint ψ hLR), ← hM, ← hM]
    linarith only [ha θ₁ h₁, ha θ₂ h₂]

end CLRT.PlugOne
