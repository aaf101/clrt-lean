module

public import CLRT.AnnulusBand
public import CLRT.AnnulusGain
public import CLRT.UpperDisagreement
public import CLRT.PoleCalibrationMoments
import all CLRT.SwapGaussianTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From integrated disagreement to the null Gaussian law in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

open Conditional (gaussian)
open Rates FirstOrder ProbabilityTheory WithLp
variable {n k N : ℕ} {a b B R α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}
    {u : Fin k → ℝ} {ψ : Test (Columns (n+2))}

theorem column_le_volume (m : Fin k → ℝ) : gaussian m ≤ volume := by
  rw [gaussian,Swap.product_density m (v:=1) one_ne_zero]
  apply le_trans _ (withDensity_one (μ := volume)).le
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_one.mpr
  unfold Swap.density
  apply Finset.prod_le_one₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _)
  intro i _
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
  refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans ?_
  · exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith [two_le_pi]))
  · exact exp_le_one_iff.mpr (by linarith [sq_nonneg (x i - m i)])


theorem null_band (ψ φ : Test (Columns k)) (m : Fin k → ℝ) (B : ℝ) :
    (∫ p in band k B, |delta ψ φ p| ∂columnsLaw 0 m) ≤
      ∫ p in band k B, |delta ψ φ p| ∂reference k := by
  apply integral_mono_measure (Measure.restrict_mono_measure
    (Measure.prod_mono le_rfl (column_le_volume m)) _) (ae_of_all _ fun p => abs_nonneg _)
  have h : IntegrableOn (fun _ => (1:ℝ)) (band k B) (reference k) :=
    integrableOn_const (band_finite _ _)
  apply h.mono' (continuous_abs.measurable.comp (ψ.measurable.sub φ.measurable)).aestronglyMeasurable
  exact ae_of_all _ fun p => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (delta_le ψ φ p)

theorem outside_band (hu : colSq u = 1) (b : ℝ) {p : Columns k}
    (hp : p ∉ band k (2*|b|/3)) : b^2 ≤ 36 * colSq (p.2 - b • u) := by
  have he (t : Fin k → ℝ) : strength t = ‖(toLp 2 t : Vec k)‖ := by
    rw [strength,←norm_sq_col, sqrt_sq (norm_nonneg _)]
  have hm : strength (b • u) = |b| := by rw [strength,colSq_smul,hu,mul_one,sqrt_sq_eq_abs]
  have hg : abs (strength p.2 - |b|) ≤ strength (p.2 - b • u) := by
    rw [←hm,he,he,he]
    exact abs_norm_sub_norm_le _ _
  have h : |b| ≤ 6*strength (p.2 - b • u) := by
    by_contra! hh
    apply hp
    exact ⟨by linarith [(abs_le.mp hg).1],by linarith [(abs_le.mp hg).2]⟩
  have hq := pow_le_pow_left₀ (abs_nonneg b) h 2
  rw [sq_abs,mul_pow,strength_sq] at hq
  norm_num at hq
  exact hq


private theorem centered_int (m : Fin k → ℝ) (N : ℕ) :
    let g := fun p : Columns k => (colSq (p.2-m))^N
    Integrable g (columnsLaw 0 m) ∧
    (∫ p, g p ∂columnsLaw 0 m) = ∫ t, t^N ∂chiSqLaw k := by
  intro g
  have he : (gaussian m).map (fun T => T-m) = gaussian 0 := by
    rw [← shifted_gaussian m,Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def,add_sub_cancel_left,Measure.map_id']
  have hm : (gaussian m).map (fun T => colSq (T-m)) = chiSqLaw k := by
    rw [← Function.comp_def,← Measure.map_map (by unfold colSq; fun_prop) (by fun_prop),he]
    rfl
  have hi := Scale.chi_power_integrable k N
  rw [←hm] at hi ⊢
  have hg := hi.comp_measurable (by unfold colSq; fun_prop)
  refine ⟨hg.comp_snd _,?_⟩
  rw [integral_map (by unfold colSq; fun_prop) (by fun_prop)]
  change (∫ p, (fun t => colSq (t-m)^N) p.2 ∂(gaussian (0:Fin k → ℝ)).prod (gaussian m)) = _
  rw [integral_fun_snd (fun t => colSq (t-m)^N),probReal_univ,one_smul]


private theorem tail_band (ψ φ : Test (Columns k)) (hu : colSq u = 1) (hb : 1 ≤ |b|)
    (N : ℕ) :
    (∫ p in (band k (2*|b|/3))ᶜ, |delta ψ φ p| ∂columnsLaw 0 (b • u)) * (1+|b|)^(2*N) ≤
      144^N * ∫ t, t^N ∂chiSqLaw k := by
  obtain ⟨hi,he⟩ := centered_int (b • u) N
  have hd : Integrable (fun p => |delta ψ φ p|) (columnsLaw 0 (b • u)) :=
    ((ψ.integrable _).sub (φ.integrable _)).abs
  rw [← he,← integral_mul_const,← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := (band k (2*|b|/3))ᶜ) (hi.const_mul _)
    (ae_of_all _ fun p => mul_nonneg (by positivity)
      (pow_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _)))
  apply integral_mono_ae (hd.integrableOn.mul_const _) (hi.const_mul _).integrableOn
  filter_upwards [ae_restrict_mem (band_measurable k (2*|b|/3)).compl] with p hp
  have hh : (1+|b|)^2 ≤ 144 * colSq (p.2 - b • u) := by
    have h₁ := outside_band hu b (p := p) hp
    nlinarith [sq_abs b]
  rw [pow_mul,← mul_pow]
  exact (mul_le_of_le_one_left (by positivity) (delta_le ψ φ p)).trans
    (pow_le_pow_left₀ (sq_nonneg _) hh N)




abbrev BandRapid (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ N : ℕ, ∀ᶠ B : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
    (∫ p in band (n+2) B, |delta ψ (clrtLevel n hα).1 p| ∂reference (n+2)) ≤ 1/B^N

/-- The smaller annulus in `sec:rapid` captures the Gaussian law when B is
two-thirds of the signal in T. Outside it, central moments give every power. -/
theorem null_rapid (hb : BandRapid C n hα) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ, feasible C n hα ψ → ∀ b : ℝ,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      disagreement (columnsLaw 0 (b • u)) ψ (clrtLevel n hα).1 * (1+|b|)^(2*N) ≤ K := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hb (2*N))
  let T := max 1 (2*R)
  let M := 144^N * ∫ t, t^N ∂chiSqLaw (n+2)
  have ht : 1 ≤ T := le_max_left _ _
  refine ⟨max ((1+T)^(2*N)) (3^(2*N)+M),by positivity,fun ψ hf b u hu => ?_⟩
  let φ := (clrtLevel n hα).1
  rcases le_or_gt |b| T with hl|hl
  · apply le_max_of_le_left
    exact (mul_le_of_le_one_left (by positivity) (disagreement_mem _ ψ φ).2).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  apply le_max_of_le_right
  let B := 2*|b|/3
  have hh := ht.trans hl.le
  have hB : 0 < B := by unfold B; linarith
  have h₀ : R ≤ B := by unfold B; linarith [show 2*R ≤ T from le_max_right _ _]
  have hi : Integrable (fun p => |delta ψ φ p|) (columnsLaw 0 (b • u)) :=
    ((ψ.integrable _).sub (φ.integrable _)).abs
  change (∫ p, |delta ψ φ p| ∂columnsLaw 0 (b • u)) * _ ≤ _
  rw [← integral_add_compl (band_measurable _ B) hi,add_mul]
  apply add_le_add _ (tail_band ψ φ hu hh N)
  have ha := (null_band ψ φ (b • u) B).trans (hR B h₀ ψ hf)
  apply (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (1+|b|)^(2*N))).trans
  rw [one_div, inv_mul_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by unfold B; linarith) _

end CLRT.Annulus

