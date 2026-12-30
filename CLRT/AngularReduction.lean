module

public import CLRT.AngularKernelIdentity
public import CLRT.NuisancePDE
public import CLRT.Independence

/-!
# From the calibrated angular limit to the Gaussian evolution

Appendix D.1–D.3. Use the actual CLRT critical value at the reduced
quadratic statistic, extract one angular law for all real s, and then
apply the nuisance-scale construction to that same subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Scale
open Nuisance GaussianLimit

/-- Smallness along the rays w=τs²/A² of Appendix D.1, with the
finite-sample argument of the known-covariance critical value. -/
def AngularSmall (n : ℕ) (α τ : ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun j =>
    let c := knownCritical n α (A j ^ 2 - τ*s^2)
    Tavg (0 : Fin (n+2)) (A j) (μ j) (↑(τ*s^2)/(A j:ℂ)^2) c
      (↑(Real.sqrt (τ*c)*s)/(A j:ℂ))) atTop (𝓝 0)

/-- The scale, growth control, and limiting evolution in Appendices D.2–D.3.
This is precisely the conclusion of `Nuisance.prepare_pde` at k=n+2.
The boundary condition at ±Cτ remains a separate assertion. -/
def Prepared (n : ℕ) (τ M : ℝ) (μ : ℕ → FinitePrior Alt) (A : ℕ → ℝ) : Prop :=
  let i := (0 : Fin (n+2))
  ∃ m : ℕ → ℕ, (∀ l, Best i (μ l) (A l) τ M (m l)) ∧
    (∀ l x, 0 ≤ x → cdf i (μ l) (A l) (x * 2^m l) / mass i (μ l) (A l) τ (2^m l)
      ≤ Nuisance.K τ M * (1+x)^M) ∧
    Tendsto (fun l => (2:ℝ)^m l / A l) atTop (𝓝 0) ∧
    (∀ᶠ l in atTop, (mass i (μ l) (A l) τ (2^m l))⁻¹ ≤
      (2 * Nuisance.K τ M * (2/τ)^M) * (A l / 2^m l)^M) ∧
    ∃ (p : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧ DifferentiableOn ℂ f domain ∧
      f (1, 0) = 1 ∧ (∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)) ∧
      (∀ vs : List (ℂ × ℂ), TendstoLocallyUniformlyOn
        (fun j => partials vs (transform i (μ (p j)) (A (p j)) τ (2^m (p j))))
        (partials vs f) atTop domain) ∧
      RealEvolution f ∧
      ∃ K' : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖f (t, y)‖ ≤ K' * t ^ (-(M/2))

/-- The fixed displacement τs² in Appendix D.1 does not alter the limiting
critical value. This also covers s=0. -/
theorem angular_critical_limit (n : ℕ) {α c₀ : ℝ} {A : ℕ → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hA : Tendsto A atTop atTop) (τ s : ℝ) :
    Tendsto (fun j => knownCritical n α (A j ^ 2 - τ*s^2)) atTop (𝓝 c₀) := by
  have ht : Tendsto (fun j => A j ^ 2 - τ*s^2) atTop atTop := by
    simp only [sq,sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (hA.atTop_mul_atTop₀ hA)
  have ht' : Tendsto (fun j => max (A j ^ 2 - τ*s^2) 0) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) ht
  exact (Calibration.cutoff_limit (chiCalibration n) hα hc₀ he).comp ht'

/-- Appendices D.1–D.3. Under the scale bound, smallness on the calibrated
rays supplies one weak angular limit satisfying all transform identities.
The Gaussian evolution and growth bounds follow on that subsequence. -/
theorem angular_reduction (n : ℕ) {α c₀ τ M : ℝ} {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hτ : 0 < τ) (ht : τ < min (1/2) (c₀/2)) (hM : 3 < M)
    (hA : Tendsto A atTop atTop) (hp : ∀ j, 0 < A j)
    (hN : ∀ j, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j))
    (hz : AngularSmall n α τ μ A) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Prepared n τ M (μ ∘ p) (A ∘ p) := by
  let i := (0 : Fin (n+2))
  let C := Real.sqrt (c₀/τ)
  have hs : τ*C^2 = c₀ := by
    rw [show C^2 = c₀/τ from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hτ.ne']
  have hC : 1 < C := by
    have h : 1 < c₀/τ := (one_lt_div hτ).mpr (by linarith [(lt_min_iff.mp ht).2])
    exact (Real.lt_sqrt zero_le_one).mpr (by simpa using h)
  obtain ⟨p,hp',ν,hν⟩ := extract_angular i μ hp
  have ha := hA.comp hp'.tendsto_atTop
  have hb : ∀ᶠ j in atTop, Z τ (μ (p j)) * Real.exp (A (p j) ^ 2 / (2*τ)) /
      A (p j) ^ ((n+2)+4) ≤ N i (A (p j)) (μ (p j)) :=
    Eventually.of_forall fun j => hN (p j)
  refine ⟨p,hp',prepare_pde i (μs := μ ∘ p) hτ hM ha (fun j => hp (p j)) hb hν hC ?_⟩
  intro s
  have hc := angular_critical_limit n hα hc₀ he ha τ s
  rw [← hs] at hc
  exact angular_identity i (μ := μ ∘ p) hτ (zero_le_one.trans hC.le)
    (fun j => hp (p j)) ha hb hν hc s ((hz s).comp hp'.tendsto_atTop)

end CLRT.Scale
