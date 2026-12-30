module

public import CLRT.ExactFavorProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration by parts with the printed field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}


def exact_core (n : ℕ) (α t a B : ℝ) (u : Fin (n+2) → ℝ) (v : Fin (n+2) → ℝ) (d : ℝ) :=
  colDot (field n (G n t) v) u * (exp (B*colDot v u) *
    slope n a d (√(threshold n α t d)) (colDot v u))


def exact_angularCore (n : ℕ) (α t a B : ℝ) (u : Fin (n+2) → ℝ) (d : ℝ) :=
  ∫ v, negDiv n (G n t) (v 0) * primitive n a B d (√(threshold n α t d))
    (colDot v u) ∂directions (n+2)


theorem exact_core_int (ht : 2 ≤ t) (u : Fin (n+2) → ℝ) (α a B : ℝ) :
    Integrable (Function.uncurry (exact_core n α t a B u))
      ((directions (n+2)).prod ((chiSqLaw (n+1)).restrict (Icc 1 2))) := by
  have hg : ContinuousOn (G n t) (Icc (-1:ℝ) 1) :=
    fun x hx => (G_diff n ht hx).continuousAt.continuousWithinAt
  have hx := transform_cont (0 : Fin (n+3))
  have hf : ContinuousOn (fun p : (Fin (n+2) → ℝ) × ℝ => G n t (p.1 0))
      (unitSet (n+2) ×ˢ Icc 1 2) :=
    (coord_comp hg 0).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hc : ContinuousOn (Function.uncurry (exact_core n α t a B u)) (unitSet (n+2) ×ˢ Icc 1 2) := by
    change ContinuousOn (fun p : (Fin (n+2) → ℝ) × ℝ => exact_core n α t a B u p.1 p.2) _
    simp only [exact_core,field_dot]
    unfold Favor.slope threshold Rates.boundary colDot
    fun_prop
  have hi := hc.integrableOn_compact (μ := (directions (n+2)).prod (chiSqLaw (n+1)))
    ((unit_compact _).prod isCompact_Icc)
  have he : ∀ᵐ v ∂directions (n+2), v ∈ unitSet (n+2) := directions_unit 0
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem he] at hi


theorem exact_core_angular (ht : 2 ≤ t) (hu : colSq u = 1) (α a B d : ℝ) :
    (∫ v, exact_core n α t a B u v d ∂directions (n+2)) = exact_angularCore n α t a B u d :=
  transfer (fun _ hx => G_diff n ht hx) (G_contDeriv n ht) hu a B d _


theorem exact_core_residual (n : ℕ) (α t ε a B : ℝ) (u v : Fin (n+2) → ℝ) :
    mainTerm n α (G n) ε t a v u * exp (B*colDot v u) =
    ε/t * ∫ d in Icc (1:ℝ) 2, exact_core n α t a B u v d ∂chiSqLaw (n+1) := by
  simp only [mainTerm,exact_core,integral_const_mul]
  ring


theorem exact_main_average (ht : 2 ≤ t) (hu : colSq u = 1) (α ε a B : ℝ) :
    let m := fun v => mainTerm n α (G n) ε t a v u * exp (B*colDot v u)
    let μ := (chiSqLaw (n+1)).restrict (Icc 1 2)
    Integrable m (directions (n+2)) ∧ Integrable (exact_angularCore n α t a B u) μ ∧
      (∫ v, m v ∂directions (n+2)) = ε/t * ∫ d, exact_angularCore n α t a B u d ∂μ := by
  intro m μ
  have hi := exact_core_int ht u α a B
  refine ⟨(hi.integral_prod_left.const_mul (ε/t)).congr
    (ae_of_all _ fun v => (exact_core_residual n α t ε a B u v).symm),
    hi.integral_prod_right.congr (ae_of_all _ (exact_core_angular ht hu α a B)),?_⟩
  unfold m
  simp_rw [exact_core_residual]
  rw [integral_const_mul,integral_integral_swap hi]
  exact congrArg (ε/t * ·) (integral_congr_ae (ae_of_all _ (exact_core_angular ht hu α a B)))


theorem exact_angular_int (ht : 2 ≤ t) (hu : colSq u = 1) (α a B d : ℝ) :
    Integrable (fun v => negDiv n (G n t) (v 0) *
      primitive n a B d (√(threshold n α t d)) (colDot v u)) (directions (n+2)) := by
  have h := div_cont n (f := G n t)
    (fun _ hx => (G_diff n ht hx).continuousAt.continuousWithinAt) (G_contDeriv n ht)
  have hj : ContinuousOn (primitive n a B d (√(threshold n α t d))) (Icc (-1:ℝ) 1) :=
    fun x _ => (primitive_deriv n a B d (√(threshold n α t d)) x).continuousAt.continuousWithinAt
  exact int_unit 0 ((coord_comp h 0).mul (dot_comp hj hu))


end CLRT.ExactFavor

