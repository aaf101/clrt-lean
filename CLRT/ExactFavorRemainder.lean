module

public import CLRT.ExactFavorAverage
public import CLRT.FavorRemainder
import all CLRT.FavorRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remainder estimate for the printed fields in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

variable {v : Fin (n+2) → ℝ}

theorem exact_cGain_favor_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε L a : ℝ)
    (u : Fin (n+2) → ℝ) : Measurable (cGain n α (G n) ε L a u) :=
  (change_measurable n hα (G_measurable n) ε L).stronglyMeasurable.integral_prod_left'.measurable


private theorem exact_point_bound {hα : α ∈ Ioo (0:ℝ) 1} (hC : 0 < C)
    (hc : ChangeEstimate n hα (G n) ε L C) (ht : 2 ≤ t) (hl : L ≤ t)
    (ha : 0 < a) (hab : a ≤ 3*b) (hbt : b/2 ≤ t) (hu : colSq u = 1)
    (hv : colSq v = 1) :
    |(mainTerm n α (G n) ε t a v u - exp (a^2/2) * cGain n α (G n) ε L a u (t • v)) *
      exp (b*t*colDot v u)| ≤
    (16 * C * ε^2 / t^2 * (a*sinh (a*zStar hα)) * exp (18*C^2 + 6*C) * exp (b*t)) *
      (exp (-(1/2)*(b*t)*(1-colDot v u)) * P n t (v 0)) := by
  have he := hc.expansion t hl v u hv hu a ha.le
  have hs := sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1)
  have hi := Favor.absorb_angle hC ha ht hab hbt (dot_mem hv hu)
  have hp := (P_mem n ht (first_mem hv)).1
  rw [abs_mul,abs_of_pos (exp_pos _),abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_assoc _ (exp _) (exp _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (profile_sq n ht hv)
      (by positivity : 0 ≤ C * ε^2 / t^2)) (mul_pos ha hs).le)
    hi (by positivity) (by positivity)).trans_eq ?_
  ring

/-- `sec:angular`. Averaging the expansion remainder against the
directional likelihood on the central shell costs at most order
ε² relative to the stated scale. -/

theorem exact_remainder_bound (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in atTop, ∀ {ε L : ℝ},
      ChangeEstimate n hα (G n) ε L C → L ≤ t → ∀ a b : ℝ, 0 < a → a ≤ 3*b →
      b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let B := b*t
      let E := fun v => (mainTerm n α (G n) ε t a v u -
        exp (a^2/2) * cGain n α (G n) ε L a u (t • v)) * exp (B*colDot v u)
      Integrable E (directions (n+2)) ∧ |∫ v, E v ∂directions (n+2)| ≤
        M * ε^2 * (a*sinh (a*zStar hα)) * radialWeight n B * P n t (u 0) / t^2 := by
  obtain ⟨_,J,_,hJ,hcap⟩ := cap_bounds n (by norm_num : (0:ℝ) < 1/2)
  refine ⟨16 * C * exp (18*C^2+6*C) * J,by positivity,?_⟩
  filter_upwards [hcap,eventually_ge_atTop (2:ℝ)] with t hcap' ht
  intro ε L hc hl a b ha hab hbt htb u hu B E
  obtain ⟨_,hf,_,_,hg,_⟩ := hcap' b hbt htb u hu
  have hs := sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1)
  let W := 16 * C * ε^2 / t^2 * (a*sinh (a*zStar hα)) * exp (18*C^2 + 6*C)
  have hW : 0 ≤ W := by unfold W; positivity
  let H := fun v => exp (-(1/2)*B*(1-colDot v u)) * P n t (v 0)
  have hi : Integrable (fun v => W * exp B * H v) (directions (n+2)) := hf.const_mul _
  have hE : AEStronglyMeasurable E (directions (n+2)) := by
    have hmeas : Measurable (fun v => exp (a^2/2) * cGain n α (G n) ε L a u (t • v) *
        exp (B*colDot v u)) := by
      have hm := exact_cGain_favor_measurable n hα ε L a u
      unfold colDot
      fun_prop
    unfold E
    simp_rw [sub_mul]
    exact (exact_main_average ht hu α ε a B).1.aestronglyMeasurable.sub hmeas.aestronglyMeasurable
  have he : ∀ᵐ v ∂directions (n+2), ‖E v‖ ≤ W * exp B * H v := by
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    rw [Real.norm_eq_abs]
    exact exact_point_bound hC hc ht hl ha hab hbt hu hv
  have hj := hi.mono' hE he
  refine ⟨hj,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm E).trans ((integral_mono_ae hj.norm hi he).trans ?_)
  rw [integral_const_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hg hW).trans_eq ?_
  unfold radialWeight W B
  ring

end CLRT.ExactFavor
