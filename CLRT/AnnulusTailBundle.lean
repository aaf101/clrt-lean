module
public import CLRT.AnnulusTailTaper
public import CLRT.AnnulusHullBundle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


variable {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {U : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem radial_zero : RadialWeight (0 : ℝ → ℝ) :=
  ⟨measurable_const,fun _ _ => le_rfl,⟨0,fun _ _ => le_rfl⟩,0,fun _ _ => rfl⟩

theorem cost_bundle (h : Profiles J S f U) (hB : 1 ≤ B) (hg : RadialWeight g)
    (α : ℝ) (p : Columns (n+2)) :
    cost (bundle J S f B g) α p ≤
      (∑ a ∈ S, cost (tilted a (fun r => clipped J (f a) B (r/B))) α p) +
      cost (quadratic g) α p := by
  rw [cost,h.bundle_average hB hg,h.reduced_bundle hB hg]
  simp only [cost,Finset.sum_add_distrib]
  exact (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans (by
    rw [add_add_add_comm]
    exact add_le_add_left (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _)) _)

theorem bundle_integrable (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 1 ≤ B) (hg : RadialWeight g) :
    Integrable (cost (n := n) (bundle J S f B g) α) (reference (n+2)) := by
  apply ((integrable_finsetSum S fun a ha => cost_integrable
    (tilted_env n a (h.radial a ha hB)) hα).add
    (cost_integrable (quadratic_env n hg) hα)).mono'
    (cost_meas (h.bundle_symmetric hB hg n) hα).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (cost_nonneg _ _ _)]
  exact cost_bundle h hB hg _ _

theorem bundle_integral (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 1 ≤ B) (hg : RadialWeight g) (E : Set (Columns (n+2))) :
    (∫ p in E, cost (bundle J S f B g) α p ∂reference (n+2)) ≤
      (∑ a ∈ S, ∫ p in E, cost (tilted a (fun r => clipped J (f a) B (r/B))) α p
        ∂reference (n+2)) + ∫ p in E, cost (quadratic g) α p ∂reference (n+2) := by
  have hi (a : ℝ) (ha : a ∈ S) := (cost_integrable
    (tilted_env n a (h.radial a ha hB)) hα).integrableOn (s:=E)
  have hq := (cost_integrable (quadratic_env n hg) hα).integrableOn (s:=E)
  rw [←integral_finsetSum _ hi,←integral_add (integrable_finsetSum _ hi) hq]
  exact integral_mono (bundle_integrable h n hα hB hg).integrableOn
    ((integrable_finsetSum _ hi).add hq) (cost_bundle h hB hg α)

private theorem L_all (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ a ∈ S, ∀ E : Set (Columns (n+2)), MeasurableSet E →
      (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 3*B ≤ strength p.2) →
      (∫ p in E, cost (tilted a (fun r => clipped J (f a) B (r/B))) α p
        ∂reference (n+2)) ≤ 1/B^N :=
    S.eventually_all.mpr fun a ha => h.L_exterior n hα a ha N

theorem bundle_exterior (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ E : Set (Columns (n+2)), MeasurableSet E →
      (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 3*B ≤ strength p.2) →
      (∫ p in E, cost (bundle J S f B 0) α p ∂reference (n+2)) ≤ 1/B^N := by
  have hL := L_all h n hα (N+1)
  filter_upwards [hL,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (S.card:ℝ)]
    with B h₁ hB h₂ E hE he
  have hb := one_pos.trans_le hB
  apply (bundle_integral h n hα hB radial_zero E).trans
  have hz (p : Columns (n+2)) : cost (quadratic 0) α p = 0 := by
    simp [cost,quadratic,reduced,average]
  simp only [hz,integral_zero,add_zero]
  apply (Finset.sum_le_card_nsmul _ _ _ (fun a ha => h₁ a ha E hE he)).trans
  rw [nsmul_eq_mul,← mul_div_assoc,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb.le N)]

theorem bundle_Q_exterior (h : Profiles J S f U) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (N D : ℕ) (hD : 1 ≤ D)
    {P : ℕ → ℝ → ℝ} {ν : ℕ} (hr : ∀ j ≤ J, RegularProfile ν (P j)) :
    ∀ᶠ B : ℝ in atTop, ∀ E : Set (Columns (n+2)), MeasurableSet E →
      (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 4*B^D ≤ strength p.2) →
      (∫ p in E, cost (bundle J S f B (fun r => max (tapered J D P B r) 0)) α p
        ∂reference (n+2)) ≤ 1/B^N := by
  have hL := L_all h n hα (N+1)
  filter_upwards [hL,Q_tapered_exterior n hα (N+1) D hD hr,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((S.card:ℝ)+1)]
    with B h₁ hQ hB h₂ E hE he
  have hb := one_pos.trans_le hB
  have hu : 3*B ≤ 4*B^D := by
    have hh := pow_le_pow_right₀ hB hD
    rw [pow_one] at hh
    linarith
  have he' (p) (hp : p ∈ E) :=
    (he p hp).imp_right (Or.imp_right fun hj => hu.trans hj)
  apply (bundle_integral h n hα hB
    (tapered_radial (fun i hi => (hr i hi).smooth.continuous) D hb) E).trans
  apply (add_le_add (Finset.sum_le_card_nsmul _ _ _ (fun a ha => h₁ a ha E hE he'))
    (hQ E hE he)).trans
  rw [nsmul_eq_mul,← mul_div_assoc,←add_div,pow_succ,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb.le N)]

end CLRT.Annulus.Tail

