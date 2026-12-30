module

public import CLRT.DirectionUpperWeight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounding the integrated squared weight and squared slope by order
log R on the two-dimensional sphere in `sec:fisher`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper

variable {k : ℕ} {R : ℝ} {v u : Fin k → ℝ}

private theorem inverse_tilt :
    ∃ K : ℝ, 0 < K ∧ ∀ t ≥ (1:ℝ), ∀ v : Fin 3 → ℝ, colSq v = 1 →
      (∫ u, tilt v t u ∂directions 3) ≤ K / t := by
  have ht := SphereEquivalent.normalized_limit (0 : Fin 3)
  rw [show (((3:ℕ):ℝ)-1)/2 = 1 by norm_num] at ht
  simp only [Real.rpow_one] at ht
  obtain ⟨c,hc⟩ := ht.isBoundedUnder_le
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  refine ⟨max c (max T 1),by positivity,?_⟩
  intro t h1 v hv
  rw [le_div_iff₀ (zero_lt_one.trans_le h1)]
  rcases le_total T t with h|h
  · rw [tilt_eq 0 hv,mul_right_comm]
    exact (hT _ h).trans (le_max_left _ _)
  · have hb : (∫ u, tilt v t u ∂directions 3) ≤ 1 := by
      have hx := integral_mono_ae (tilt_int 0 hv (zero_le_one.trans h1))
        (integrable_const (1:ℝ)) ((directions_unit 0).mono fun u hu =>
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (zero_le_one.trans h1)) (gap_nonneg hv hu)))
      simpa using hx
    exact (mul_le_of_le_one_left (zero_le_one.trans h1) hb).trans
      (h.trans ((le_max_left _ _).trans (le_max_right _ _)))

private theorem slope_sq_bound (hv : colSq v = 1) (hu : colSq u = 1) (hR : 0 < R) :
    (slope v R u)^2 ≤ 1 + Real.exp 1 * (∫ t in Ioc (1:ℝ) (R^2), tilt v t u) := by
  let L := slope v R u
  have hg := gap_nonneg hv hu
  have hl : L^2 * gap v u ≤ 1 := by
    unfold L slope
    rw [div_pow,one_pow,one_div,mul_comm,← div_eq_mul_inv,
      div_le_one (sq_pos_of_pos (rad_pos v hR u))]
    rw [rad,chord_sq hv hu]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*gap v u by positivity),
      show 0 ≤ 1/R by positivity,Real.sqrt_nonneg (2*gap v u)]
  have hi : IntegrableOn (fun t => tilt v t u) (Ioc (1:ℝ) (R^2)) :=
    (show Continuous (fun t => tilt v t u) by unfold tilt; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hs : Ioc (1:ℝ) (L^2) ⊆ Ioc 1 (R^2) :=
    Ioc_subset_Ioc_right (pow_le_pow_left₀ (slope_range v hR u).1 (slope_range v hR u).2 _)
  rw [← sub_le_iff_le_add',← integral_const_mul]
  have hi' := hi.const_mul (Real.exp 1)
  refine le_trans ?_ (setIntegral_mono_set hi'
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (ae_of_all _ fun _ hx => hs hx))
  have hj : IntegrableOn (fun _ => (1:ℝ)) (Ioc (1:ℝ) (L^2)) := integrableOn_const
  refine le_trans ?_ (setIntegral_mono_on hj (IntegrableOn.mono_set hi' hs) measurableSet_Ioc ?_)
  · rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one]
    exact le_max_left _ _
  intro t ht
  rw [tilt,← Real.exp_add,Real.one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_right ht.2 hg]

private theorem slope_integrable (v : Fin k → ℝ) (hR : 0 < R) :
    Integrable (fun u => (slope v R u)^2) (directions k) := by
  refine (integrable_const (R^2)).mono' ((slope_meas v R).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (slope_range v hR u).1 (slope_range v hR u).2 _

private theorem tilt_joint (j : Fin k) (hv : colSq v = 1) (R : ℝ) :
    Integrable (Function.uncurry (fun u t => tilt v t u))
      ((directions k).prod (volume.restrict (Ioc (1:ℝ) (R^2)))) := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact ((measurable_snd.neg.mul ((gap_meas v).comp measurable_fst)).exp).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (directions_unit j),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hu ht
    change ‖tilt v p.2 p.1‖ ≤ (1:ℝ)
    rw [tilt,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans ht.1.le))
      (gap_nonneg hv hu)

private theorem slope_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → 1 ≤ Real.log R →
      ∀ v : Fin 3 → ℝ, colSq v = 1 →
        (∫ u, (slope v R u)^2 ∂directions 3) ≤ K * Real.log R := by
  obtain ⟨A,hA,hb⟩ := inverse_tilt
  refine ⟨1 + Real.exp 1 * (2*A),by positivity,?_⟩
  intro R hr hl v hv
  have hR := zero_lt_one.trans_le hr
  have hq : (1:ℝ) ≤ R^2 := by nlinarith
  let I := Ioc (1:ℝ) (R^2)
  have hj := tilt_joint 0 hv R
  have hi : Integrable (fun u => ∫ t in I, tilt v t u) (directions 3) := hj.integral_prod_left
  have h := integral_mono_ae (slope_integrable v hR)
    ((integrable_const (1:ℝ)).add (hi.const_mul (Real.exp 1))) ((directions_unit 0).mono
      fun u hu => slope_sq_bound hv hu hR)
  rw [integral_add' (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_integral_swap hj] at h
  apply h.trans
  rw [add_mul,one_mul,mul_assoc]
  apply add_le_add hl
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have ht : ContinuousOn (fun t => 1/t) (Icc (1:ℝ) (R^2)) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (zero_lt_one.trans_le hx.1).ne')
  have hm : IntegrableOn (fun t => A * (1/t)) (Ioc 1 (R^2)) := (ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul A
  refine (setIntegral_mono_on hj.integral_prod_right hm measurableSet_Ioc
    (fun t ht => (hb _ ht.1.le v hv).trans_eq (by rw [mul_one_div]))).trans_eq ?_
  rw [integral_const_mul,← intervalIntegral.integral_of_le hq,
    integral_one_div (by rw [uIcc_of_le hq]; simp),div_one,Real.log_pow]
  push_cast
  ring

/-- In dimension three the sum of the two integrals on the right of
the weighted Fisher inequality is at most a constant times log R. -/
theorem energy :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → 1 ≤ Real.log R →
      ∀ v : Fin 3 → ℝ, colSq v = 1 →
        (∫ u, (weight v R u)^2 ∂directions 3) +
          (∫ u, (slope v R u)^2 ∂directions 3) ≤ K * Real.log R := by
  obtain ⟨A,hA,h⟩ := slope_energy
  refine ⟨(4^2+1)*A,by positivity,?_⟩
  intro R hr hl v hv
  have he := h R hr hl v hv
  have hb : (∫ u, (weight v R u)^2 ∂directions 3) ≤
      ∫ u, 4^2 * (slope v R u)^2 ∂directions 3 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((slope_integrable v (zero_lt_one.trans_le hr)).const_mul _)
      ((directions_unit 0).mono fun u hu => ?_)
    have hh := weight_range hv hr hu
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ hh.1 hh.2 _
  rw [integral_const_mul] at hb
  linarith only [he,hb]

end CLRT.DirectionUpper
