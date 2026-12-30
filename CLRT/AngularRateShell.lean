module
public import CLRT.AngularRateShellUniform
public import CLRT.ABCMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The angular shell measured in Q coordinates in Appendix J. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real WithLp
namespace CLRT.AngularMixture
open Annulus.Tail FirstOrder
open Rates
variable {k n : ℕ} {α : ℝ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}

variable {ψ : Test (Columns (n+2))} {κ z v : ℝ}

private theorem gain_le_one (ψ φ : Test (Columns k)) (V W : Fin k → ℝ) :
    gain (columnsLaw V W) ψ φ ≤ 1 := by
  apply le_trans (sub_le_self _ (integral_nonneg fun p => (φ.bounds p).1))
  simpa using integral_mono (ψ.integrable (columnsLaw V W)) (integrable_const (1:ℝ))
    (fun p => (ψ.bounds p).2)

private theorem angular_le_one (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (v : ℝ) :
    signedGain ψ φ V v ≤ 1 := by
  unfold signedGain
  have h₁ := gain_le_one ψ φ (√v • V) (√(1-v) • V)
  have h₂ := gain_le_one ψ φ ((-√v) • V) (√(1-v) • V)
  linarith

private def slice (F : Test ((Fin k → ℝ) × ℝ)) (V : Fin k → ℝ) : Test ℝ :=
  ⟨fun t => F.reject (V,t),F.measurable.comp (measurable_const.prodMk measurable_id),
    fun _ => F.bounds _⟩

private def average (F : Test ((Fin k → ℝ) × ℝ)) (hv : v ∈ Ioo (0:ℝ) (1/2)) :
    Test (Fin k → ℝ) where
  reject V := ∫ t in Ioo 0 (√v), F.reject (V,t)
  measurable := F.measurable.stronglyMeasurable.integral_prod_right'.measurable
  bounds V := by
    refine ⟨integral_nonneg fun _ => (F.bounds _).1,?_⟩
    apply le_trans (integral_mono ((slice F V).integrable _) (integrable_const (1:ℝ))
      (fun _ => (F.bounds _).2))
    rw [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ,
      ←measureReal_def,Real.volume_real_Ioo,sub_zero,max_eq_left (sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by linarith [hv.2])

/-- Spherical energy shell with t ranging from zero to the fixed upper angle. -/
def shellIntegral (v z : ℝ) (F : ((Fin k → ℝ) × ℝ) → ℝ) : ℝ :=
  ∫ y in Icc z (z+1), ∫ t in Ioo 0 (√v),
    ∫ u, F (√(2*y) • u,t) ∂directions k

private theorem shell_eq (F : Test ((Fin k → ℝ) × ℝ)) (hv : v ∈ Ioo (0:ℝ) (1/2)) :
    shellIntegral v z F.reject =
      ∫ y in Icc z (z+1), ∫ u, (average F hv).reject (√(2*y) • u) ∂directions k := by
  apply integral_congr_ae
  filter_upwards with y
  let G : Test (ℝ × (Fin k → ℝ)) := ⟨fun p => F.reject (√(2*y) • p.2,p.1),
    F.measurable.comp (by fun_prop),
    fun _ => F.bounds _⟩
  exact (integral_prod G.reject (G.integrable
    ((volume.restrict (Ioo 0 (√v))).prod (directions k)))).symm.trans
      (integral_prod_symm G.reject (G.integrable _))


private def angularTest (hf : feasible C n hα ψ) : Test ((Fin (n+2) → ℝ) × ℝ) :=
  ⟨fun p => signedGain ψ (clrtLevel n hα).1 p.1 (p.2^2),
    by
      have hh := (angularDensity_continuous ψ (clrtLevel n hα).1 0).measurable
      unfold angularDensity at hh
      simpa only [zero_mul,exp_zero,mul_one] using hh,
    fun p => ⟨signedGain_nonneg hf p.1 (p.2^2), angular_le_one ψ (clrtLevel n hα).1 p.1 (p.2^2)⟩⟩

private theorem angular_estimate (hf : feasible C n hα ψ) (hz : 1 ≤ z)
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (hκ : 0 < κ)
    (hi : Integrable (angularDensity ψ (clrtLevel n hα).1 (κ/2)) (angularMeasure (n+2) v))
    (F : Test ((Fin (n+2) → ℝ) × ℝ)) {A : ℝ} (he : ∀ p, F.reject p ≤ A*(angularTest hf).reject p) :
    spatialFactor n * shellIntegral v z F.reject ≤
      (A * (∫ V, ∫ t in Ioo 0 (√v), angularDensity ψ (clrtLevel n hα).1 (κ/2) (V,t)))
        * exp (-κ*z) := by
  rw [shell_eq F hv,←integral_const_mul A]
  apply shell_of_weight hκ.le hz (average F hv) _ (hi.integral_prod_left.const_mul A)
  intro V
  have h (t : ℝ) : angularDensity ψ (clrtLevel n hα).1 (κ/2) (V,t) =
      (angularTest hf).reject (V,t) * exp (κ*Q V) := by
    simp only [angularDensity,angularTest,Q,show κ/2 * colSq V = κ * (colSq V/2) by ring]
  simp_rw [h,integral_mul_const,average]
  rw [← mul_assoc,← integral_const_mul A]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact integral_mono ((slice F V).integrable _)
    (((slice (angularTest hf) V).integrable _).const_mul _) fun t => he (V,t)


def orientedGain (ψ φ : Test (Columns k)) (σ : ℝ) (p : (Fin k → ℝ) × ℝ) :=
  gain (columnsLaw ((σ * √(p.2^2)) • p.1) (√(1 - p.2^2) • p.1)) ψ φ

private def orientedTest (hf : feasible C n hα ψ) (σ : ℝ) : Test ((Fin (n+2) → ℝ) × ℝ) where
  reject := orientedGain ψ (clrtLevel n hα).1 σ
  measurable := by
    let f := fun (p : Columns (n+2)) => gain (columnsLaw p.1 p.2) ψ (clrtLevel n hα).1
    have h : Continuous f := (continuous_power ψ).sub (continuous_power _)
    have hc := h.comp (show Continuous (fun p : (Fin (n+2) → ℝ) × ℝ =>
      ((σ * √(p.2^2)) • p.1,√(1-p.2^2) • p.1)) by fun_prop)
    exact hc.measurable
  bounds p :=
    ⟨sub_nonneg.mpr (Oracle.all_shifts C (known_clrt_condSimilar n hα) hf p.1
      (σ * √(p.2^2)) (√(1-p.2^2))),gain_le_one _ _ _ _⟩

private theorem oriented_le (hf : feasible C n hα ψ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p : (Fin (n+2) → ℝ) × ℝ) :
    (orientedTest hf σ).reject p ≤ 2 * (angularTest hf).reject p := by
  have h₁ := ((orientedTest hf 1).bounds p).1
  have h₂ := ((orientedTest hf (-1)).bounds p).1
  rcases hσ with rfl|rfl <;>
    simp only [orientedTest,orientedGain,one_mul,neg_one_mul,angularTest,signedGain] at * <;>
    linarith


/-- Appendix J.6. The energy shell bound in the printed coordinates, including the
factor two for either component. Taking the moment directly at κ/2 removes the
polynomial prefactor. -/
theorem shell_bound (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (hv : v ∈ Ioo (0:ℝ) (1/2)) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ ψ, feasible C n hα ψ → ∀ z : ℝ, 1 ≤ z →
      shellIntegral v z (fun p => signedGain ψ (clrtLevel n hα).1 p.1 (p.2^2)) ≤
        B * exp (-κ*z) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        shellIntegral v z (orientedGain ψ (clrtLevel n hα).1 σ) ≤
          2 * B * exp (-κ*z) := by
  obtain ⟨L,hL,h⟩ := (ABC.moments C n hα ha).1.uniform v hv (κ/2)
    ⟨by linarith [hκ.1],by linarith [hκ.2]⟩
  have hs := shell_spatial_pos n
  refine ⟨L / spatialFactor n,div_pos hL hs,?_⟩
  intro ψ hf z hz
  obtain ⟨hi,hl⟩ := h ψ hf
  constructor
  · apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc,mul_div_cancel₀ _ hs.ne']
    apply le_trans (angular_estimate hf hz hv hκ.1 hi (angularTest hf) (A:=1)
      (fun _ => by rw [one_mul]))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hl (exp_pos _).le
  intro σ hσ
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc,mul_left_comm _ 2,mul_div_cancel₀ _ hs.ne']
  apply le_trans (angular_estimate hf hz hv hκ.1 hi (orientedTest hf σ) (oriented_le hf hσ))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl two_pos.le) (exp_pos _).le

end CLRT.AngularMixture
