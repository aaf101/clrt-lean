module

public import CLRT.FavorShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Integrating the positive part of the field's divergence against the likelihood. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}

theorem angular_int (ht : 2 ≤ t) (hu : colSq u = 1) (α a B d : ℝ) :
    Integrable (fun v => negDiv n (g n t) (v 0) *
      primitive n a B d (√(threshold n α t d)) (colDot v u)) (directions (n+2)) := by
  have h := div_cont n (f := g n t)
    (fun _ hx => (g_diff n ht hx).continuousAt.continuousWithinAt) (g_contDeriv n ht)
  have hj : ContinuousOn (primitive n a B d (√(threshold n α t d))) (Icc (-1:ℝ) 1) :=
    fun x _ => (primitive_deriv n a B d (√(threshold n α t d)) x).continuousAt.continuousWithinAt
  exact int_unit 0 ((coord_comp h 0).mul (dot_comp hj hu))

private theorem scalar_core {p D k X π₀ π₁ : ℝ} (hp : 0 ≤ p) (ht : 0 < t)
    (hD : t*p - C/t ≤ D) (hC : 0 ≤ C) (hk : 0 ≤ k) (hu : k ≤ π₁)
    (hl : X ≤ 1 → π₀ ≤ k) :
    t*π₀ * (if X ≤ 1 then p else 0) - C/t * π₁ ≤ D*k := by
  have hs : t*π₀ * (if X ≤ 1 then p else 0) ≤ t*p*k := by
    split
    next h =>
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hl h) (by positivity)
    next => rw [mul_zero]; positivity
  have he := mul_le_mul_of_nonneg_left hu (div_nonneg hC ht.le)
  exact (sub_le_sub hs he).trans (by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right hD hk)

def radialWeight (n : ℕ) (B : ℝ) := sphereF (0:Fin (n+2)) (B^2)

theorem radialWeight_pos (n : ℕ) (B : ℝ) : 0 < radialWeight n B := sphereF_pos _ (sq_nonneg _)

def weight (B γ : ℝ) (u v : Fin (n+2) → ℝ) :=
  exp (-γ*B*(1-colDot v u))

def capProfile (t B : ℝ) (u v : Fin (n+2) → ℝ) :=
  if B*(1-colDot v u) ≤ 1 then P n t (v 0) else 0

structure CapControl (u : Fin (n+2) → ℝ) (t B γ c C : ℝ) : Prop where
  base : Integrable (weight B γ u) (directions (n+2))
  active : Integrable (capProfile t B u) (directions (n+2))
  tail : exp B * (∫ v, weight B γ u v ∂directions (n+2)) ≤ C * radialWeight n B
  center : c * radialWeight n B * P n t (u 0) ≤
    exp B * ∫ v, capProfile t B u v ∂directions (n+2)

variable {p q A : ℝ}

private theorem core_step (ht : 2 ≤ t) (hu : colSq u = 1)
    (hcap : CapControl u t B γ c C)
    (hk : ∀ x ∈ Icc (-1:ℝ) 1,
      let K := primitive n a B d (√(threshold n α t d)) x
      0 ≤ K ∧ K ≤ q*exp (-γ*B*(1-x)) ∧ (B*(1-x) ≤ 1 → p ≤ K)) :
    t*p * (∫ v, capProfile t B u v ∂directions (n+2)) -
      (((n:ℝ)+5)/t*q) * (∫ v, weight B γ u v ∂directions (n+2)) ≤
        angularCore n α t a B u d := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hcap.active.const_mul _) (hcap.base.const_mul _)]
  refine integral_mono_ae ((hcap.active.const_mul _).sub (hcap.base.const_mul _))
    (angular_int ht hu α a B d) ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  obtain ⟨hk₁,hk₂,hk₃⟩ := hk _ (dot_mem hv hu)
  simp only [capProfile,weight,mul_assoc (((n:ℝ)+5)/t)]
  exact scalar_core (P_mem n ht (first_mem hv)).1.le (by linarith : 0 < t)
    (negDiv_lower n ht (first_mem hv)) (by positivity) hk₁ hk₂ hk₃

theorem core_bound (ht : 2 ≤ t) (hu : colSq u = 1) (hcap : CapControl u t B γ c C)
    (hp : 0 < p) (hq : 0 < q) (hA : 0 ≤ A)
    (hk : ∀ x ∈ Icc (-1:ℝ) 1,
      let K := primitive n a B d (√(threshold n α t d)) x
      0 ≤ K ∧ K ≤ q*(A*exp B)*exp (-γ*B*(1-x)) ∧ (B*(1-x) ≤ 1 → p*(A*exp B) ≤ K)) :
    A * radialWeight n B * (t*(p*c)*P n t (u 0) - (((n:ℝ)+5)*q*C)/t) ≤
      angularCore n α t a B u d := by
  have ht' : 0 < t := by linarith
  refine le_trans ?_ (core_step ht hu hcap hk)
  have he := mul_le_mul_of_nonneg_left hcap.center (show 0 ≤ t*p*A by positivity)
  have hf := mul_le_mul_of_nonneg_left hcap.tail
    (show 0 ≤ ((n:ℝ)+5)/t*q*A by positivity)
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [he,hf]

end CLRT.Favor
