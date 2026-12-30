module

public import CLRT.AnnulusQCore
public import CLRT.AnnulusCriticalSeries
public import CLRT.AnnulusCriticalTransition
public import CLRT.RateThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integrated quadratic approximation at the critical level in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

open MeasureTheory Tail Real ABC
variable {B C D α : ℝ} {N M : ℕ} {A P : ℕ → ℝ → ℝ}

private theorem bound_three (N : ℕ) (hB : 4 ≤ B) :
    1/B^(N+1) + (1/B^(N+1) + 1/B^(N+1)) ≤ 1/B^N := by
  have hb : 0 < B := by linarith
  rw [pow_succ]
  field_simp
  linarith

private theorem residual_integral (M : ℕ) (hB : 4 ≤ B)
    (hC : 0 < C) (hD : 0 < D) (hm : Measurable (qResidual n J M P A α B))
    (hc : IntegrableOn (clipResidual n J M P α B) (core (n+2) B (4*B^M)) (reference (n+2)))
    (h₀ : (∫ p in core (n+2) B (4*B^M), clipResidual n J M P α B p ∂reference (n+2)) ≤
      1/B^(N+1))
    (h₁ : (∫ p, priced n (2*(J+1)) 1 (4*C) B (4*B^M) p ∂reference (n+2)) ≤ 1/B^(N+1))
    (h₂ : (∫ p, priced n 0 M D B (4*B^M) p ∂reference (n+2)) ≤ 1/B^(N+1))
    (hp : ∀ p ∈ core (n+2) B (4*B^M),
      qResidual n J M P A α B p ≤ clipResidual n J M P α B p +
        (priced n (2*(J+1)) 1 (4*C) B (4*B^M) p + priced n 0 M D B (4*B^M) p)) :
    IntegrableOn (qResidual n J M P A α B) (core (n+2) B (4*B^M)) (reference (n+2)) ∧
    (∫ p in core (n+2) B (4*B^M), qResidual n J M P A α B p ∂reference (n+2)) ≤
      1/B^N := by
  let E := core (n+2) B (4*B^M)
  have hb : 0 < B := by linarith
  have hi := priced_int n (2*(J+1)) 1 (4*C) hb (4*B^M)
  have hj := priced_int n 0 M D hb (4*B^M)
  have hk := hi.add hj
  have ha := hc.add hk.integrableOn
  have hae := (ae_restrict_mem (μ:=reference (n+2)) (core_measurable (n+2) B (4*B^M))).mono hp
  have ht : IntegrableOn (qResidual n J M P A α B) E (reference (n+2)) :=
    ha.mono' hm.aestronglyMeasurable (by
      filter_upwards [hae] with p h
      rw [Real.norm_of_nonneg (qResidual_nonneg _ _ _ _ _ _ _ _)]
      exact h)
  refine ⟨ht,(integral_mono_ae ht ha hae).trans ?_⟩
  rw [integral_add' hc hk.integrableOn]
  apply le_trans _ (bound_three N hB)
  refine add_le_add h₀ ((setIntegral_le_integral hk ?_).trans ?_)
  · exact ae_of_all _ fun p => add_nonneg
      (priced_nonneg n _ _ (by positivity) hb _ p) (priced_nonneg n _ _ hD hb _ p)
  rw [integral_add' hi hj]
  exact add_le_add h₁ h₂


/-- The positive tapered weight cancels the remaining linear term at the critical level
up to any prescribed inverse power. This includes both the transition and clipping errors. -/
theorem Q_approximation (n J N : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (he : α = alphaZero) (hJ : n+N+2 ≤ J)
    {A : ℕ → ℝ → ℝ} (ha : A 0 = bump) (hr : ∀ i ≤ J, RegularBump (A i)) :
    ∃ P : ℕ → ℝ → ℝ, P 0 = profile (n+1) bump ∧
      (∀ j ≤ J, RegularProfile (n+1) (P j)) ∧
      ∀ᶠ B : ℝ in atTop,
        let M := n+N+5
        let W := fun r => max (tapered J M P B r) 0
        let R := fun p => |boundaryValue (n:=n) (quadratic W) α
          (strength p.2) (dStat p) + target n J α B A p|
        let E := core (n+2) B (4*B^M)
        RadialWeight W ∧ IntegrableOn R E (reference (n+2)) ∧
          (∫ p in E, R p ∂reference (n+2)) ≤ 1/B^N := by
  have hz : zStar hα = 1 :=
    (sq_eq_sq₀ (zStar_spec hα).1.le zero_le_one).mp
      (by rw [one_pow]; exact (threshold_regimes hα).2.1.mp he)
  obtain ⟨P,hp,hP,C,hC,hc⟩ := critical_assembly n J hα hz
    (heat_series n J 0 (by norm_num)) (heat_series n J 1 (by norm_num))
    (heat_series n J 2 le_rfl) A ha hr
  have hh : CoarseHeat n := fun m hm _ hf => heat_transition n m hm hf
  obtain ⟨D,hD,hd⟩ := coarse_total hα hz hh hP
  let M := n+N+5
  have hM : 2 ≤ M := by unfold M; omega
  have hc' := Q_boundary_clip n hα (N+1) M (Nat.succ_pos n) hp hP
  have h₁ := priced_total n (2*(J+1)) 1 (N+1) (show 0 < 4*C by positivity) (by omega)
  have h₂ := priced_total n 0 M (N+1) hD (by unfold M; omega)
  refine ⟨P,hp,hP,?_⟩
  filter_upwards [hc,hd,hc',h₁,h₂,small_log,eventually_ge_atTop (4:ℝ)]
    with B hcb hdb hclip hi ho hl hB
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hu : B ≤ B^M := by simpa using pow_le_pow_right₀ hb' (show 1 ≤ M by omega)
  have hi' := hi (4*B^M) (by rw [pow_one]; linarith)
  have ho' := ho (4*B^M) (by linarith)
  refine ⟨tapered_radial (fun j hj => (hP j hj).smooth.continuous) M hb,?_⟩
  exact residual_integral (A:=A) (P:=P) (α:=α) (J:=J) (n:=n) (N:=N) M hB hC hD
    (qResidual_meas hα he hr hP hb M) hclip.1 hclip.2 hi' ho'
    (fun p h => qResidual_priced hα he hr hP hB hl hM hC hD (hcb M) (hdb M) h)

end Critical
end CLRT.Annulus
