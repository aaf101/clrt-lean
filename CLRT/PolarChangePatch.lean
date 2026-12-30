module

public import CLRT.PolarChangeHyper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {M B η x s w : ℝ}

def slopeCost (z M : ℝ) := (1 + 2 * margin M / z) * M

def errorCost (z M a s t : ℝ) :=
  slopeCost z M * (a*sinh (a*z)) * exp (margin M * (a*s + a/t))

def crudeCost (z M a : ℝ) :=
  (z + 2 * margin M)^2 * a^2 * exp ((z + 2 * margin M) * a)

theorem errorCost_nonneg {z : ℝ} (hz : 0 < z) (hM : 2 ≤ M) (ha : 0 ≤ a)
    (s t : ℝ) : 0 ≤ errorCost z M a s t := by
  have hp : 0 < M := by linarith
  have := margin_pos hM
  have := sinh_nonneg_iff.mpr (by positivity : 0 ≤ a*z)
  unfold errorCost slopeCost
  positivity

theorem patch_approx {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    (ht : 2 ≤ t) (hd : d ∈ Icc (1:ℝ) 2) (ha : 0 ≤ a) (hx : |x| ≤ 1)
    (hw : |w| ≤ s) (hs : s ≤ 1) (hδ : |δ| ≤ η*M) (hδ' : |δ| ≤ M/t) :
    let Y := threshold n α t d
    |patch Y δ a d x w - δ * axialWeight a d x w Y| ≤
      errorCost (zStar hα) M a s t * δ^2 ∧
    |patch Y δ a d x w - δ| ≤ |δ| * crudeCost (zStar hα) M a := by
  intro Y
  let z := zStar hα
  have hz : 0 < z := (zStar_spec hα).1
  have ht' : 0 < t := by linarith
  let r := margin M * (s+1/t)
  have hr : 0 ≤ r := by
    have := margin_pos h.min
    have := (abs_nonneg _).trans hw
    unfold r
    positivity
  have hr' : r ≤ 2 * margin M := by
    have hu : 1/t ≤ 1 := (div_le_iff₀ ht').mpr (by linarith)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith : s+1/t ≤ 2) (margin_pos h.min).le
  obtain ⟨c,C,K,hc,hK,hS⟩ := h.valid t ht d hd δ hδ
  have hg : Measurable (axialWeight a d x w) := by unfold axialWeight; fun_prop
  have hu (y : ℝ) (hy : y ∈ Icc (c/2) (2*C)) (hh : |y-Y| ≤ K*|δ|) :=
    project_range h.min ht hd hx hw (h.radius t ht d hd) hδ'
      (root_move hc hK hS.cutoff hy hh)
  have he (y : ℝ) (hy : y ∈ Icc (c/2) (2*C)) (hh : |y-Y| ≤ K*|δ|) :
      |axialWeight a d x w y - axialWeight a d x w Y| ≤ errorCost z M a s t * |δ| := by
    obtain ⟨h₁,h₂,h₃⟩ := hu y hy hh
    refine (local_cosh ha hz hr hr' h₁ h₂ h₃).trans_eq ?_
    rw [errorCost,slopeCost,show a*r = margin M * (a*s + a/t) by unfold r;ring]
    ring
  obtain ⟨hi,heq⟩ := signed_weighted hS hg he
  refine ⟨heq,?_⟩
  have hb (y : ℝ) :
      ‖signed Y δ y * axialWeight a d x w y - signed Y δ y‖ ≤
        |signed Y δ y| * crudeCost z M a := by
    rw [norm_eq_abs,← mul_sub_one,abs_mul]
    by_cases hy : signed Y δ y = 0
    · rw [hy,abs_zero,zero_mul,zero_mul]
    obtain ⟨hm,hh⟩ := signed_support hS hy
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact crude_cosh ha ((hu y hm hh).1.trans (add_le_add_right hr' _))
  have hh := norm_integral_le_of_norm_le
    ((signed_int Y δ).abs.mul_const (crudeCost z M a)) (ae_of_all _ hb)
  rw [norm_eq_abs,integral_sub hi (signed_int Y δ),(signed_mass hS).1,
    integral_mul_const,(signed_mass hS).2] at hh
  exact hh

end CLRT.Favor

