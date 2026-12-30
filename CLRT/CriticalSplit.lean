module

public import CLRT.CriticalBoundaryDefs
public import CLRT.CriticalEndpoint
public import CLRT.ABCPart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular split in the threshold case of `sec:rapid`

Only the centered angular integral is used near zero. On the remaining
interval the uncentered kernel is absolutely integrable. At exponent −1
the identity reduces to evaluation at zero.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.ABC CLRT.Singularity
namespace CLRT.Critical

variable {v d : ℝ} {a : ℂ} {f : ℝ → ℂ}

/-- Split the regularized integral at any positive angle, including
the upper endpoint. -/
theorem renorm_split (hd : d ∈ Ioc (0:ℝ) v)
    (hi : IntegrableOn (fun x : ℝ => (x:ℂ)^a * (f x - f 0)) (Ioc 0 v)) :
    renorm a v f = (d:ℂ)^(a+1) * f 0 +
      (a+1) * (∫ x in Ioc d v, (x:ℂ)^a * f x) +
      (a+1) * ∫ x in Ioc (0:ℝ) d, (x:ℂ)^a * (f x - f 0) := by
  by_cases ha : a = -1
  · simp [ha,renorm_endpoint]
  have hn : (0:ℝ) ∉ uIcc d v := by rw [uIcc_of_le hd.2]; exact fun h => hd.1.not_ge h.1
  have hp := (intervalIntegral.intervalIntegrable_cpow (μ := volume) (r := a) (Or.inr hn)).1
  have h₁ := hi.mono_set (Ioc_subset_Ioc_right hd.2)
  have h₂ := hi.mono_set (Ioc_subset_Ioc_left hd.1.le)
  have h₃ : IntegrableOn (fun x : ℝ => (x:ℂ)^a * f x) (Ioc d v) := by
    simpa only [IntegrableOn,Pi.add_def,mul_sub,sub_add_cancel] using h₂.add (hp.mul_const (f 0))
  have he := setIntegral_union (Ioc_disjoint_Ioc.mpr
    ((min_le_left d v).trans (le_max_right 0 d))) measurableSet_Ioc h₁ h₂
  rw [Ioc_union_Ioc_eq_Ioc hd.1.le hd.2] at he
  have hi' := integral_cpow (a := d) (b := v) (Or.inr ⟨ha,hn⟩)
  rw [intervalIntegral.integral_of_le hd.2] at hi'
  have hne : a+1 ≠ 0 := fun h => ha (eq_neg_of_add_eq_zero_left h)
  rw [renorm,he]
  simp_rw [mul_sub ((_:ℂ)^a)]
  rw [integral_sub h₃ (hp.mul_const _),integral_mul_const,hi']
  field_simp
  ring

variable {X : Type} [MeasurableSpace X]

/-- The analytic estimates required of a single summand of `eq:ABC`.
Here the small-angle integral is centered before integrating. -/
structure Estimates (μ : Measure X) (g : X → ℂ → ℝ → ℂ) (s : ℂ → ℂ)
    (v : ℝ) (d : X → ℝ) (B : Set X) : Prop where
  left : ∀ᶠ t : ℝ in 𝓝[<] 1,
    Measurable (fun p : X × ℝ => g p.1 t p.2) ∧
    Integrable (fun p => g p t 0) μ ∧
    Integrable (fun p : X × ℝ => (p.2:ℂ)^(s t) * (g p.1 t p.2 - g p.1 t 0))
      (μ.prod (volume.restrict (Ioc (0:ℝ) v)))
  outer : AnalyticAt ℂ (fun z => ∫ p in Bᶜ, (v:ℂ)^(s z+1) * g p z 0 ∂μ) 1
  small : AnalyticAt ℂ (fun z => ∫ p, ∫ x in Ioc (0:ℝ) (d p),
    (x:ℂ)^(s z) * (g p z x - g p z 0) ∂volume ∂μ) 1

end CLRT.Critical
