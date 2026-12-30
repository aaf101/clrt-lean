module

public import CLRT.ABCDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three evaluations of the kernel in `eq:ABC` admit the
same polynomial Gaussian envelope. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

variable {k : ℕ} {α B : ℝ}

/-- Common bounds for the observed, boundary and reference statistics. -/
structure Stats (B : ℝ) (y d : Columns k → ℝ) : Prop where
  ym : Measurable y
  dm : Measurable d
  yn : ∀ p, 0 ≤ y p
  dn : ∀ p, 0 ≤ d p
  bound : ∀ p, y p + d p ≤ colSq p.1 + B

theorem stats_data (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Stats (k := n+2) (knownCritical n α 0) yStat dStat := by
  refine ⟨yStat_measurable, dStat_measurable, yStat_nonneg, dStat_nonneg, ?_⟩
  intro p
  rw [dStat,add_sub_cancel]
  exact le_add_of_nonneg_right (critical_positive n hα _).le

theorem stats_ref (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Stats (knownCritical n α 0) (yRef n α) (fun _ => 0) := by
  have hm : Measurable (yRef n α) :=
    (knownCritical_measurable n hα).comp (by unfold colSq; fun_prop)
  refine ⟨hm, measurable_const, fun _ => (critical_positive n hα _).le, fun _ => le_rfl, ?_⟩
  intro p
  rw [add_zero]
  exact (FirstOrder.cutoff_upper (n+1) hα (colSq p.2)).trans
    (le_add_of_nonneg_left (by unfold colSq; positivity))

theorem stats_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Stats (knownCritical n α 0) (yBound n α) dStat := by
  refine ⟨data_Y_measurable n hα, dStat_measurable, fun p => (data_Y_mem n hα p).1,
    dStat_nonneg, ?_⟩
  intro p
  rw [add_comm]
  exact add_le_add (sub_le_self _ (yStat_nonneg p)) (data_Y_mem n hα p).2

theorem Stats.J_measurable {y d : Columns k → ℝ} (h : Stats B y d) (L : ℂ) :
    Measurable (fun p : ℝ × ℝ × Columns k =>
      J (L-p.1) (colSq p.2.2.2) (y p.2.2) (d p.2.2) p.2.1) := by
  have hy := h.ym
  have hd := h.dm
  unfold J colSq
  fun_prop

private theorem poly_bound {x q y d X : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hX : 0 ≤ X) (hu : q+y+d ≤ X+B) :
    x/2 * ((1+q*1^2)*y + 1*(q+d)) ≤ x * ((1+|B|)^2 * (1+X)^2) := by
  let P := (1+|B|)*(1+X)
  have h : 1+q+y+d ≤ P := by
    unfold P
    linarith [le_abs_self B, mul_nonneg (abs_nonneg B) hX]
  have h₁ : 1 ≤ P := by linarith
  have h₂ : 0 ≤ P := zero_le_one.trans h₁
  have ha : (1+q)*y ≤ P^2 :=
    (mul_le_mul (by linarith : 1+q ≤ P) (by linarith : y ≤ P) hy h₂).trans_eq (sq _).symm
  have hb : q+d ≤ P^2 := (show q+d ≤ P by linarith).trans (by nlinarith)
  rw [← mul_pow,div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by change _ ≤ P^2; linarith) hx

/-- A uniform linear factor in the angle, with the same quadratic
Gaussian majorant for all three evaluations. -/
theorem Stats.J_bound {y d : Columns k → ℝ} (h : Stats B y d)
    {L ξ x : ℝ} (hL : L < 1) (hξ : ξ ∈ Icc 0 L) (hx : x ∈ Icc (0:ℝ) 1) (p : Columns k) :
    ‖J ((L:ℂ)-ξ) (colSq p.2) (y p) (d p) x - Complex.exp (((L:ℂ)-ξ)*↑(colSq p.2/2))‖ ≤
      x * (((1+|B|)^2 * Real.exp (L*B/2)) *
        ((1+colSq p.1+colSq p.2)^2 * Real.exp (L*(colSq p.1+colSq p.2)/2))) := by
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have ht : 0 ≤ colSq p.1 := by unfold colSq; positivity
  have hl := sub_nonneg.mpr hξ.2
  have hp : 0 ≤ ((L:ℂ)-ξ).re := by simpa only [Complex.sub_re,Complex.ofReal_re]
  have hs : ‖(L:ℂ)-ξ‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_of_nonneg hl]
    exact (sub_le_self _ hξ.1).trans hL.le
  have he : colSq p.2+y p+d p ≤ (colSq p.1+colSq p.2)+B := by linarith [h.bound p]
  rw [← J_zero _ _ (y p) (d p)]
  refine (norm_J_sub_zero_le hp hs hq (h.yn p) (h.dn p) hx).trans ?_
  have h₁ := poly_bound hx.1 hq (h.yn p) (h.dn p) (add_nonneg ht hq) he
  have h₂ : Real.exp (((L:ℂ)-ξ).re*(colSq p.2+y p+d p)/2) ≤
      Real.exp (L*B/2) * Real.exp (L*(colSq p.1+colSq p.2)/2) := by
    rw [← Real.exp_add, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      show L*B/2+L*(colSq p.1+colSq p.2)/2 = L*((colSq p.1+colSq p.2)+B)/2 by ring]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul (sub_le_self _ hξ.1) he (add_nonneg (add_nonneg hq (h.yn p)) (h.dn p))
        (hξ.1.trans hξ.2)) (by norm_num))
  have hx' := hx.1
  exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

end CLRT.ABC
