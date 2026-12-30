module

public import CLRT.FavorCore
public import CLRT.FavorCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrated remainder estimate on the central shell in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder

variable {n : ℕ} {a B d r x z D : ℝ}

variable {ε α C L t b : ℝ} {u v : Fin (n+2) → ℝ}

private theorem absorb_angle (hC : 0 < C) (ha : 0 < a)
    (ht : 2 ≤ t) (hab : a ≤ 3*b) (hbt : b/2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    exp (C * (a * √(1-x^2) + a/t)) * exp (b*t*x) ≤
      exp (18*C^2 + 6*C) * exp (b*t) * exp (-(1/2)*(b*t)*(1-x)) := by
  have hp : 0 < t := by linarith
  have hb : 0 < b := by linarith
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hs : (a * √(1-x^2))^2 ≤ 36*(b*t)*(1-x) := by
    rw [mul_pow,Real.sq_sqrt hu]
    have hg : a^2 ≤ 18*(b*t) := by nlinarith
    calc
      _ ≤ 18*(b*t)*(2*(1-x)) := mul_le_mul hg (by nlinarith [sq_nonneg (1-x)]) hu
        (by positivity)
      _ = _ := by ring
  have h' : C * (a * √(1-x^2)) ≤ 18*C^2+b*t*(1-x)/2 := by
    linarith only [hs,sq_nonneg (36*C - a * √(1-x^2))]
  have hk : a/t ≤ 6 := (div_le_iff₀ hp).mpr (by linarith)
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [h',mul_le_mul_of_nonneg_left hk hC.le]


theorem cGain_favor_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε L a : ℝ)
    (u : Fin (n+2) → ℝ) : Measurable (cGain n α (g n) ε L a u) :=
  (change_measurable n hα (g_measurable n) ε L).stronglyMeasurable.integral_prod_left'.measurable


private theorem point_bound {hα : α ∈ Ioo (0:ℝ) 1} (hC : 0 < C)
    (hc : ChangeEstimate n hα (g n) ε L C) (ht : 2 ≤ t) (hl : L ≤ t)
    (ha : 0 < a) (hab : a ≤ 3*b) (hbt : b/2 ≤ t) (hu : colSq u = 1)
    (hv : colSq v = 1) :
    |(mainTerm n α (g n) ε t a v u - exp (a^2/2) * cGain n α (g n) ε L a u (t • v)) *
      exp (b*t*colDot v u)| ≤
    (C * ε^2 / t^2 * (a*sinh (a*zStar hα)) * exp (18*C^2 + 6*C) * exp (b*t)) *
      (exp (-(1/2)*(b*t)*(1-colDot v u)) * P n t (v 0)) := by
  have he := hc.expansion t hl v u hv hu a ha.le
  have hs := sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1)
  have hi := absorb_angle hC ha ht hab hbt (dot_mem hv hu)
  have hp := (P_mem n ht (first_mem hv)).1
  rw [abs_mul,abs_of_pos (exp_pos _),abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_assoc _ (exp _) (exp _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (field_sq n ht hv)
      (by positivity : 0 ≤ C * ε^2 / t^2)) (mul_pos ha hs).le)
    hi (by positivity) (by positivity)).trans_eq ?_
  ring


/-- `sec:angular`. Averaging the expansion remainder against the
directional likelihood on the central shell costs at most order
ε² relative to the stated scale. -/
theorem remainder_bound (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in atTop, ∀ {ε L : ℝ},
      ChangeEstimate n hα (g n) ε L C → L ≤ t → ∀ a b : ℝ, 0 < a → a ≤ 3*b →
      b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let B := b*t
      let E := fun v => (mainTerm n α (g n) ε t a v u -
        exp (a^2/2) * cGain n α (g n) ε L a u (t • v)) * exp (B*colDot v u)
      Integrable E (directions (n+2)) ∧ (∫ v, E v ∂directions (n+2)) ≤
        M * ε^2 * (a*sinh (a*zStar hα)) * radialWeight n B * P n t (u 0) / t^2 := by
  obtain ⟨_,J,_,hJ,hcap⟩ := cap_bounds n (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C * exp (18*C^2+6*C) * J,by positivity,?_⟩
  filter_upwards [hcap,eventually_ge_atTop (2:ℝ)] with t hcap' ht
  intro ε L hc hl a b ha hab hbt htb u hu B E
  obtain ⟨_,hf,_,_,hg,_⟩ := hcap' b hbt htb u hu
  have hs := sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1)
  let W := C * ε^2 / t^2 * (a*sinh (a*zStar hα)) * exp (18*C^2 + 6*C)
  have hW : 0 ≤ W := by unfold W; positivity
  let H := fun v => exp (-(1/2)*B*(1-colDot v u)) * P n t (v 0)
  have hi : Integrable (fun v => W * exp B * H v) (directions (n+2)) := hf.const_mul _
  have hE : AEStronglyMeasurable E (directions (n+2)) := by
    have hmeas : Measurable (fun v => exp (a^2/2) * cGain n α (g n) ε L a u (t • v) *
        exp (B*colDot v u)) := by
      have hm := cGain_favor_measurable n hα ε L a u
      unfold colDot
      fun_prop
    unfold E
    simp_rw [sub_mul]
    exact (main_average ht hu α ε a B).1.aestronglyMeasurable.sub hmeas.aestronglyMeasurable
  have he : ∀ᵐ v ∂directions (n+2), ‖E v‖ ≤ W * exp B * H v := by
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    rw [Real.norm_eq_abs]
    exact point_bound hC hc ht hl ha hab hbt hu hv
  have hj := hi.mono' hE he
  refine ⟨hj,(integral_mono_ae hj hi (he.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hg hW).trans_eq ?_
  unfold radialWeight W B
  ring

end CLRT.Favor
