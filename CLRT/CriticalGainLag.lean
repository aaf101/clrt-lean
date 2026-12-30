module

public import CLRT.CriticalGainDefs
public import CLRT.ABCLagBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder Volterra

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R P : ℝ}

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D ρ ξ t : ℝ} {z : ℂ}

private theorem angular_meas (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hd : 0 < D) (hz : z ∈ V) :
    Measurable (fun p : (ℝ × ℝ) × ℝ =>
      A s w z (max 0 (min D p.2)) p.1.2) := by
  let clip (p : (ℝ × ℝ) × ℝ) := max 0 (min D p.2)
  have hm (m : ℕ) : Continuous (fun p => w z m (clip p)) :=
    (hw.weight_joint h.opened m).comp_continuous (f := fun p => (z,clip p))
      (by unfold clip; fun_prop) (fun p => ⟨hz,le_max_left _ _,max_le hd.le (min_le_left _ _)⟩)
  unfold A Kummer.amplitude
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun i => ?_)
  exact (hm i).measurable.mul (by fun_prop)

/-- Measurability in both variables for the lag-integrated gain kernel. -/
theorem H_measurable (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hd : 0 < D) (hz : z ∈ V) (k : ℕ) :
    Measurable (Function.uncurry (H s w ν D z k)) := by
  let g (p : ℝ × ℝ) (ξ : ℝ) := (ξ:ℂ)^(exponent ν z - 1) *
    A s w z (max 0 (min D ξ)) p.2 * (2 * Real.pi * (z-ξ)) ^ (-((k:ℂ)/2)) *
    Complex.exp ((1-1/(z-ξ))*p.1)
  have hm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    exact (((show Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (p.2:ℂ)^(exponent ν z - 1)) by fun_prop).mul (angular_meas h hw hd hz)).mul
      (by fun_prop)).mul (by fun_prop)
  have he : Function.uncurry (H s w ν D z k) = fun p => ∫ ξ in Ioc (0:ℝ) D, g p ξ := by
    funext p
    unfold Function.uncurry
    rw [H,intervalIntegral.integral_of_le hd.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => by
      simp only [g,min_eq_right hξ.2,max_eq_right hξ.1.le]
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- The exponential phase is nonpositive at the base scale for every lag. -/
private theorem phase_upper (hd : D ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ) :
    ∀ᶠ z : ℂ in 𝓝 1, ∀ ξ ∈ Icc (0:ℝ) D, (1-1/(z-ξ)).re ≤ ρ := by
  let g := fun p : ℂ × ℝ => (1-1/(p.1-p.2)).re
  let U := interior {p | g p < ρ}
  have hi : ({(1:ℂ)} : Set ℂ) ×ˢ Icc (0:ℝ) D ⊆ U := by
    rintro ⟨z,ξ⟩ ⟨hz,hξ⟩
    change z = 1 at hz
    subst z
    have hp := sub_pos.mpr (hξ.2.trans_lt hd.2)
    have hn : (1:ℂ)-ξ ≠ 0 := by exact_mod_cast hp.ne'
    have hc : ContinuousAt g (1,ξ) := by
      unfold g
      fun_prop (disch := assumption)
    have ht : g (1,ξ) < ρ := by
      have he : g (1,ξ) = 1-1/(1-ξ) := by
        change (1-1/((1:ℂ)-ξ)).re = _
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,
          ← Complex.ofReal_sub,Complex.ofReal_re]
      rw [he]
      linarith [(one_le_div hp).mpr (sub_le_self (1:ℝ) hξ.1)]
    exact mem_interior_iff_mem_nhds.mpr (hc.eventually (eventually_lt_nhds ht))
  obtain ⟨W,I,ho,_,hW,hI,hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hi
  filter_upwards [ho.mem_nhds (hW (mem_singleton (1:ℂ)))] with z hz
  intro ξ hξ
  exact le_of_lt (show g (z,ξ) < ρ from interior_subset (hsub ⟨hz,hI hξ⟩))

private def pref (k : ℕ) (z : ℂ) (ξ : ℝ) :=
  (2 * Real.pi * (z-ξ)) ^ (-((k:ℂ)/2))

private theorem pref_upper (k : ℕ) (hd : D < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z : ℂ in 𝓝 1, ∀ ξ ∈ Icc (0:ℝ) D, ‖pref k z ξ‖ ≤ K := by
  have ht := Complex.continuous_re.continuousAt (x := 1)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.eventually (eventually_gt_nhds (show D < (1:ℂ).re by simpa)))
  let K := Metric.closedBall (1:ℂ) r ×ˢ Icc (0:ℝ) D
  have hc : ContinuousOn (Function.uncurry (pref k)) K :=
    (prefactor_H_analytic k).continuousOn.comp
      (f := fun p : ℂ × ℝ => p.1-p.2) (by fun_prop)
      (fun p hp => lag_shift (hsub hp.1) hp.2)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 B,by positivity,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (1:ℂ) hr] with z hz
  exact fun ξ hξ => (hB (z,ξ) ⟨hz,hξ⟩).trans (le_max_right _ _)

private def Hbase (k : ℕ) (ν : ℝ) (z : ℂ) (P ξ : ℝ) :=
  (ξ:ℂ)^(exponent ν z-1) * pref k z ξ * Complex.exp ((1-1/(z-ξ))*P)

private theorem base_measurable (k : ℕ) (ν : ℝ) (z : ℂ) (P : ℝ) :
    Measurable (Hbase k ν z P) := by
  unfold Hbase pref
  fun_prop

private theorem H_as_lag (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν : ℝ)
    (hd : 0 < D) (z : ℂ) (k : ℕ) (P x : ℝ) :
    H s w ν D z k P x = ∫ ξ in Ioc (0:ℝ) D, Hbase k ν z P ξ * A s w z ξ x := by
  rw [H,intervalIntegral.integral_of_le hd.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
  unfold Hbase pref
  ring

private theorem base_integrable (k : ℕ) (hd : D ∈ Ioo (0:ℝ) 1)
    {a M : ℝ} (ha : 0 < a) (hm : 0 < M) (hz : a ≤ (exponent ν z).re)
    (hp : ∀ ξ ∈ Icc (0:ℝ) D, ‖pref k z ξ‖ ≤ M)
    (hf : ∀ ξ ∈ Icc (0:ℝ) D, (1-1/(z-ξ)).re ≤ ρ) (hP : 0 ≤ P) :
    IntegrableOn (Hbase k ν z P) (Ioc (0:ℝ) D) ∧
    (∫ ξ in Ioc (0:ℝ) D, ‖Hbase k ν z P ξ‖) ≤
      (∫ ξ in Ioc (0:ℝ) D, ξ^(a-1)) * M * Real.exp (ρ*P) := by
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
    (by linarith : -1 < a-1)).1.mul_const M).mul_const (Real.exp (ρ*P))
  have hb : ∀ᵐ ξ ∂volume.restrict (Ioc (0:ℝ) D),
      ‖Hbase k ν z P ξ‖ ≤ ξ^(a-1)*M*Real.exp (ρ*P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    have h := Ioc_subset_Icc_self hξ
    have h₁ := hξ.1
    rw [Hbase,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos h₁,Complex.norm_exp,
      Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h₁
      (hξ.2.trans hd.2.le) (sub_le_sub_right hz 1)) (hp _ h) (norm_nonneg _)
      (by positivity)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hf _ h) hP))
        (Real.exp_pos _).le (by positivity)
  have hu := hi.mono' (base_measurable k ν z P).aestronglyMeasurable hb
  exact ⟨hu,by simpa only [integral_mul_const] using integral_mono_ae hu.norm hi hb⟩

private theorem H_region (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hz : z ∈ V) (k : ℕ) (P : ℝ) {B E : ℝ} (hB : 0 < B)
    (hb : ∀ ξ ∈ Icc (0:ℝ) D, ∀ x ∈ Icc (0:ℝ) v,
      ‖A s w z ξ x‖ ≤ B ∧ ‖A s w z ξ x - A s w z ξ 0‖ ≤ B*x)
    (hi : IntegrableOn (Hbase k ν z P) (Ioc (0:ℝ) D))
    (hu : (∫ ξ in Ioc (0:ℝ) D, ‖Hbase k ν z P ξ‖) ≤ E)
    (hx : x ∈ Icc (0:ℝ) v) :
    ‖H s w ν D z k P x‖ ≤ E * B ∧
    ‖H s w ν D z k P x - H s w ν D z k P 0‖ ≤ E * B * x := by
  let g := Hbase k ν z P
  have hint (y : ℝ) (hy : y ∈ Icc (0:ℝ) v) :
      IntegrableOn (fun ξ => g ξ * A s w z ξ y) (Ioc (0:ℝ) D) := by
    have hc : ContinuousOn (fun ξ => A s w z ξ y) (Ioc (0:ℝ) D) :=
      (h.A_continuous hw hv he).comp (f := fun ξ => ((z,ξ),y)) (by fun_prop)
        (fun _ hξ => ⟨⟨hz,Ioc_subset_Icc_self hξ⟩,hy⟩)
    refine (hi.norm.mul_const B).mono' (hi.aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb ξ (Ioc_subset_Icc_self hξ) y hy).1 (norm_nonneg _)
  rw [H_as_lag _ _ _ hd.1,H_as_lag _ _ _ hd.1,← integral_sub (hint x hx)
    (hint 0 (left_mem_Icc.mpr hv.le))]
  have heq : (∫ ξ in Ioc (0:ℝ) D, ‖g ξ‖ * B) ≤ E*B := by
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hu hB.le
  constructor
  · refine (norm_integral_le_of_norm_le (hi.norm.mul_const B) ?_).trans heq
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb ξ (Ioc_subset_Icc_self hξ) x hx).1 (norm_nonneg _)
  · refine (norm_integral_le_of_norm_le ((hi.norm.mul_const B).mul_const x) ?_).trans
      (by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right heq hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb ξ (Ioc_subset_Icc_self hξ) x hx).2 (norm_nonneg _)

/-- A common exponential envelope for H and its angular Lipschitz
constant. The rate may be any positive number on a sufficiently small
complex neighborhood, and is negative at every real scale just below one. -/
theorem critical_H_bounds (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (k : ℕ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z : ℂ in 𝓝 1, ∀ r : ℝ,
      (r = ρ ∨ ∃ t : ℝ, z = t ∧ D < t ∧ r = 1-1/t) →
      ∀ P ≥ (0:ℝ), ∀ x ∈ Icc (0:ℝ) v,
        ‖H s w ν D z k P x‖ ≤ K * Real.exp (r*P) ∧
        ‖H s w ν D z k P x - H s w ν D z k P 0‖ ≤ K * Real.exp (r*P) * x := by
  obtain ⟨M,hM,hpref⟩ := pref_upper k hd.2
  obtain ⟨B,hB,hb⟩ := h.A_lipschitz hw hv he
  let a := (exponent ν 1).re / 2
  have hω := exponent_pos (z := 1) hν (by simp)
  have ha := half_pos hω
  let I := ∫ ξ in Ioc (0:ℝ) D, ξ^(a-1)
  have hz : ∀ᶠ z : ℂ in 𝓝 1, a ≤ (exponent ν z).re :=
    ((Complex.continuous_re.continuousAt.comp
      (analytic_exponent ν V 1 h.contains).continuousAt).eventually
        (eventually_ge_nhds (half_lt_self hω)))
  refine ⟨max 1 (I*M*B),by positivity,?_⟩
  filter_upwards [hz,hpref,phase_upper hd hρ,h.opened.mem_nhds h.contains] with z hw' hp hf hi
  intro r hr P hP x hx
  have hphase : ∀ ξ ∈ Icc (0:ℝ) D, (1-1/(z-ξ)).re ≤ r := by
    rcases hr with rfl|⟨t,rfl,ht,rfl⟩
    · exact hf
    intro ξ hξ
    rw [← Complex.ofReal_sub,← Complex.ofReal_one,← Complex.ofReal_div,
      ← Complex.ofReal_sub,Complex.ofReal_re]
    exact sub_le_sub_left (one_div_le_one_div_of_le (sub_pos.mpr (hξ.2.trans_lt ht))
      (sub_le_self _ hξ.1)) _
  obtain ⟨hint,hup⟩ := base_integrable k hd ha hM hw' hp hphase hP
  have hle : I*M*Real.exp (r*P)*B ≤ max 1 (I*M*B)*Real.exp (r*P) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  obtain ⟨h₁,h₂⟩ := H_region h hw hd hv he hi k P hB (hb z hi) hint hup hx
  exact ⟨h₁.trans hle,h₂.trans (mul_le_mul_of_nonneg_right hle hx.1)⟩

end CLRT.ABC
