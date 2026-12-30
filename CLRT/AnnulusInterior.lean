module
public import CLRT.AnnulusControl
public import CLRT.AnnulusHullActual
public import CLRT.AnnulusTailBundle
public import CLRT.AnnulusTailBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The finite mixture on the central annulus (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

variable {J N : ℕ} {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {A : ℕ → ℝ → ℝ}

theorem core_subset (k : ℕ) (B U : ℝ) : core k B U ⊆ disc k U := by
  intro p hp
  exact ⟨mem_univ _,mem_closedBall_zero_iff.mpr ((sup_norm_le_sqrt p.2).trans hp.1.2)⟩

theorem error_meas (hα : α ∈ Ioo (0:ℝ) 1) (hm : Measurable K)
    {R : Columns (n+2) → ℝ} (hr : Measurable R) : Measurable (error K α R) := by
  unfold error
  simp only [← Real.norm_eq_abs]
  exact ((Tail.boundary_meas hm hα).sub hr).norm

theorem target_meas (h : Profiles J S f A) (n : ℕ) (α B : ℝ) :
    Measurable (target n J α B A) := by
  unfold target
  by_cases he : α = alphaZero
  · simp only [ite_eq_left he]
    have ht : Measurable (fun p : Columns (n+2) => strength p.2) := by unfold strength colSq; fun_prop
    have hd : Measurable (dStat (k := n+2)) := by unfold dStat yStat colSq colDot; fun_prop
    exact (hd.div (ht.pow_const 2)).mul
      ((assembled_continuous (fun i hi => (h.residual i hi).smooth.continuous) B).measurable.comp ht)
  · simp only [ite_eq_right he]; exact measurable_const

theorem cancel (h : Profiles J S f A) (hB : 0 < B) {U : ℝ} (hU : 3*B ≤ U)
    (p : Columns (n+2)) :
    (core (n+2) B (3*B)).indicator (target n J α B A) p +
      (core (n+2) B U).indicator (-target n J α B A) p = 0 := by
  by_cases hp : p ∈ core (n+2) B (3*B)
  · have hp' : p ∈ core (n+2) B U := ⟨⟨hp.1.1,hp.1.2.trans hU⟩,hp.2⟩
    simp [hp,hp']
  rw [indicator_of_notMem hp,zero_add]
  by_cases hx : p ∈ core (n+2) B U
  · have ht : 3*B < strength p.2 := lt_of_not_ge fun hh => hp ⟨⟨hx.1.1,hh⟩,hx.2⟩
    have he : assembled J A B (strength p.2/B) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hz : A i (strength p.2/B) = 0 := by
        by_contra hn
        have hup := ((h.residual i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).support hn).2
        linarith [(div_le_iff₀ hB).mp hup]
      rw [hz,mul_zero]
    simp [hx,target,he]
  · rw [indicator_of_notMem hx]

private theorem mixture_boundary (h : Profiles J S f A) (n : ℕ) (α : ℝ)
    (hB : 1 ≤ B) (ht : 0 < t) (hd : 0 ≤ d) :
    boundaryValue (n:=n) (bundle J S f B 0) α t d =
      ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B (t/B) (d/t^2) := by
  have hb := one_pos.trans_le hB
  have hz (t y d : ℝ) : reduced (n:=n) (quadratic 0) t y d = 0 := by
    simp [reduced,average,quadratic]
  rw [boundaryValue,h.reduced_bundle hB Tail.radial_zero,h.reduced_bundle hB Tail.radial_zero,
    hz,hz,add_zero,add_zero,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← boundary_L n α a (f := clipped J (f a) B) (h.radial a ha hB) hb
    (div_pos ht hb) (div_nonneg hd (sq_nonneg _)),mul_div_cancel₀ _ hb.ne',
    mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  rfl

theorem central_error (h : Profiles J S f A)
    (hm : Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B x w)
      (fun B x w => if α = alphaZero then w * assembled J A B x else 0)) :
    ∃ D > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∀ p ∈ core (n+2) B (3*B),
      error (bundle J S f B 0) α (target n J α B A) p ≤
        D*((1/B^2)^(J+1) + (4*(log B)^2/B^2)^(J+1)) := by
  obtain ⟨D,hD,hbound⟩ := hm
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound,small_log,eventually_ge_atTop (1:ℝ)] with B hh hl hB p hp
  have hb := one_pos.trans_le hB
  obtain ⟨ht,hd,hdt⟩ := core_bounds hb hl hp
  have hx : strength p.2 / B ∈ Icc (1/2:ℝ) 3 :=
    ⟨(le_div_iff₀ hb).mpr (by linarith [hp.1.1]),(div_le_iff₀ hb).mpr hp.1.2⟩
  have hw : dStat p / strength p.2 ^ 2 ∈ Icc (0:ℝ) (1/16) :=
    ⟨div_nonneg (dStat_nonneg p) (sq_nonneg _),(div_le_iff₀ (sq_pos_of_pos ht)).mpr
      (by linarith)⟩
  rw [error,mixture_boundary h n α hB ht (dStat_nonneg p)]
  apply (hh _ hx _ hw).trans
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ hw.1 ?_ _)) hD.le
  have hs : B^2 ≤ 4 * strength p.2 ^ 2 := by
    nlinarith [(sq_le_sq₀ (half_pos hb).le ht.le).mpr hp.1.1]
  rw [div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos hb)]
  exact (mul_le_mul hd hs (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem core_budget (k J N : ℕ) (hj : k+N ≤ J) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ B : ℝ in atTop,
      D*((1/B^2)^(J+1) + (4*(log B)^2/B^2)^(J+1)) * ((3*B)^k * unitVol k) ≤ 1/B^N := by
  have hv : 0 ≤ unitVol k := ENNReal.toReal_nonneg
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D*2*3^k*unitVol k),
    (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0:ℝ)<1/4 by norm_num)] with B hB hc hl
  have hb := one_pos.trans_le hB
  change ‖(log B)^2‖ ≤ 1/4*‖B‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_pos hb] at hl
  have h₁ : 1/B^2 ≤ 1/B := by rw [div_le_div_iff₀ (by positivity) hb]; nlinarith
  have h₂ : 4*(log B)^2/B^2 ≤ 1/B := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith [mul_le_mul_of_nonneg_right hl hb.le]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (by positivity) h₁ (J+1))
      (pow_le_pow_left₀ (by positivity) h₂ (J+1))) hD.le) (by positivity : 0 ≤ (3*B)^k * unitVol k)).trans
  rw [← two_mul,div_pow,one_pow,mul_pow]
  have hp := pow_le_pow_right₀ hB hj
  field_simp
  rw [pow_succ]
  have hx := mul_le_mul hc hp (pow_nonneg hb.le _) hb.le
  rw [pow_add] at hx
  linarith only [hx]

private theorem within {R : Columns (n+2) → ℝ} {D : ℝ}
    (hm : Measurable (error K α R)) (hB : 0 < B) (hD : 0 ≤ D)
    (hb : ∀ p ∈ core (n+2) B (3*B), error K α R p ≤ D) :
    IntegrableOn (error K α R) (core (n+2) B (3*B)) (reference (n+2)) ∧
    (∫ p in core (n+2) B (3*B), error K α R p ∂reference (n+2)) ≤
      D*((3*B)^(n+2)*unitVol (n+2)) := by
  have hf := (measure_mono (core_subset (n+2) B (3*B))).trans_lt (disc_finite _ _).lt_top
  have : IsFiniteMeasure ((reference (n+2)).restrict (core (n+2) B (3*B))) :=
    isFiniteMeasure_restrict.mpr hf.ne
  have hn (p) (hp : p ∈ core (n+2) B (3*B)) : ‖error K α R p‖ ≤ D := by
    rw [Real.norm_eq_abs,error,abs_abs]
    exact hb p hp
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable D ((ae_restrict_mem
    (core_measurable _ _ _)).mono hn),?_⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← disc_size _ (show 0 ≤ 3*B by positivity)]
  exact (norm_setIntegral_le_of_norm_le_const hf hn).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (core_subset _ _ _) (disc_finite _ _)) hD)

theorem exterior_condition {p : Columns k} {U : ℝ} (hp : p ∈ (core k B U)ᶜ) :
    (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ U ≤ strength p.2 := by
  by_contra! h
  exact hp ⟨⟨h.2.1.le,h.2.2.le⟩,h.1.le⟩

/-- Appendix F.4 (`sec:rapid`). All linear mixture errors, including the
region outside the expanding annulus, with a test-independent slope. -/
theorem L_component (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1)
    (h : Profiles J S f A) (hj : n+2+N ≤ J)
    (hm : Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (clipped J (f a) B) B x w)
      (fun B x w => if α = alphaZero then w * assembled J A B x else 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℝ in atTop, Component (bundle J S f B 0) C hα
      B c (3*B) (target n J α B A) N := by
  obtain ⟨D,hD,he⟩ := central_error h hm
  obtain ⟨c,hc,hs⟩ := h.central_gap n
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hs,core_budget _ _ _ hj hD,eventually_ge_atTop (1:ℝ),
    Tail.bundle_exterior h n hα N] with B he' hs' hv hB ho
  have hsym := h.bundle_symmetric hB Tail.radial_zero n
  have hmeas := error_meas hα hsym.meas (target_meas h n α B)
  have hi := within hmeas (one_pos.trans_le hB) (by positivity) he'
  exact ⟨hsym,h.bundle_monotone hB Tail.radial_zero n,hs' _ Tail.radial_zero,
    hc.le,le_rfl,Tail.bundle_integrable h n hα hB Tail.radial_zero,
    fun _ hf => h.bundle_gain hB Tail.radial_zero hf, hi.1,hi.2.trans hv,
    ho _ (core_measurable _ _ _).compl (fun _ hp => exterior_condition hp)⟩

end CLRT.Annulus
