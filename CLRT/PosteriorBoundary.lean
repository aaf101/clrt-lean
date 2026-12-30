module
public import CLRT.PosteriorStrip

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Projection cutoff and integrated strip estimates for the posterior comparison (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {a z l r M E d c θ q₀ : ℝ}

private theorem root_change (hc : 0 < c) (hq : 0 < q₀) (hd : 0 ≤ d) :
    q₀ * |√(ABC.Y c q₀ d) - √c| ≤ √c * d := by
  have hl : ABC.Y c q₀ d ≤ c :=
    max_le hc.le (mul_le_of_le_one_right hc.le (sub_le_self _ (by positivity)))
  have hs : c - ABC.Y c q₀ d ≤ c*d/q₀ := by
    have h : c*(1-d/(q₀+c)) ≤ ABC.Y c q₀ d := le_max_right _ _
    have hh := div_le_div_of_nonneg_left hd hq (le_add_of_nonneg_right hc.le)
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hh hc.le]
  have hy : 0 ≤ ABC.Y c q₀ d := le_max_left _ _
  have hy' := Real.sqrt_le_sqrt hl
  rw [abs_of_nonpos (sub_nonpos.mpr hy')]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hc)
  have hx := (le_div_iff₀ hq).mp hs
  have hg := mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hy')) (sqrt_nonneg (ABC.Y c q₀ d))
  have h₁ := Real.sq_sqrt hc.le
  have h₂ := Real.sq_sqrt hy
  linarith only [hx,hg,congrArg (· * d) h₁,congrArg (· * q₀) h₁,congrArg (· * q₀) h₂]

/-- Uniform absolute-projection threshold error in Appendix G.1, for t ≥ B/2. -/
theorem threshold (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ b q d : ℝ, 0 < b → b^2/4 ≤ q → 0 ≤ d →
      |√(ABC.Y (knownCritical m α q) q d) - zStar hα| ≤ K*(1+d)/b^2 := by
  obtain ⟨C,hC,h⟩ := Oracle.cut_rate m hα
  let Y := knownCritical m α 0
  refine ⟨4 * (C + √Y),by positivity,?_⟩
  intro b q d hb hq hd
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hc : 0 < knownCritical m α q := FirstOrder.cutoff_positive (m+1) hα q
  have hu : knownCritical m α q ≤ Y := FirstOrder.cutoff_upper (m+1) hα q
  have ht := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hu) hd
  have he := (mul_le_mul_of_nonneg_left (abs_sub_le (√(ABC.Y (knownCritical m α q) q d))
    (√(knownCritical m α q)) (zStar hα)) hp.le)
  rw [mul_add] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,h q hp,root_change hc hp hd,ht,mul_nonneg hC.le hd,sqrt_nonneg Y,
    mul_le_mul_of_nonneg_right hq (abs_nonneg (√(ABC.Y (knownCritical m α q) q d)-zStar hα))]

private theorem envelope (ha : 0 < a) (hl : 0 ≤ l) {δ : ℝ}
    (hδ' : δ ≤ 1/16) :
    exp (a*(M+δ*l)) ≤ cap a (M^2) (l^2) := by
  rw [cap,exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ' hl) ha.le
  linarith only [h,sq_nonneg (a-8*M),sq_nonneg (a-l/2),sq_nonneg M,sq_nonneg l]

def factor (M z : ℝ) := 2*M*(1+2/z) + (2+M)

/-- Bound the positive part by the integrable projection strip. The
envelope m multiplies (1+d) exp(a(M+δ√d)) in the two perturbation bounds. -/
theorem near {δ m H : ℝ} (ha : 0 < a) (hz : 0 < z) (hM : z ≤ M)
    (hr : r ∈ Icc (0:ℝ) M) (hm : 0 ≤ m) (hl : 0 ≤ l) (hδ : δ ≤ 1/16)
    (ht : exp (a*M)*|θ-z| ≤ m*(1+l^2)*exp (a*(M+δ*l)))
    (hH : |H-cosh (a*r)| ≤ a^2*(m*(1+l^2)*exp (a*(M+δ*l))))
    (hg : (r ≤ θ ∧ cosh (a*z) < H) ∨ (θ ≤ r ∧ H < cosh (a*z))) :
    |H-cosh (a*z)| ≤ Window.strip a (M^2) (factor M z * m) (z^2) (r^2,l^2) := by
  have hp := hz.trans_le hM
  obtain ⟨hw,hh⟩ := positive_strip ha hz hM hr ht hH hg
  let U := m*(1+l^2)*exp (a*(M+δ*l))
  have hu : 0 ≤ U := by unfold U; positivity
  have hf : 0 ≤ factor M z := by unfold factor; positivity
  have he : factor M z * U ≤ Window.width a (M^2) (factor M z*m) (l^2) := by
    unfold U Window.width
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (envelope ha hl hδ) (by positivity)
  have hr' : |r^2-z^2| ≤ Window.width a (M^2) (factor M z*m) (l^2) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hr.1 hz.le)]
    refine le_trans (mul_le_mul (by linarith [hr.2] : r+z ≤ 2*M) hw
      (abs_nonneg _) (by positivity)) ?_
    refine le_trans ?_ he
    change 2*M*((1+2/z)*U) ≤ factor M z * U
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hu
  obtain ⟨hl',hu'⟩ := abs_le.mp hr'
  unfold Window.strip
  dsimp only
  rw [ite_eq_left (show r^2 ∈ Icc _ _ from ⟨by linarith only [hl'],by linarith only [hu']⟩)]
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg a)))
  rw [mul_comm (2+M),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hu) (sq_nonneg a)

/-- Prior to integration over T in `eq:fisher`. The first term prices
the two sides of the strip and the second prices r > M. -/
def bill (a z M m D : ℝ) (n S : Fin k → ℝ) :=
  Window.strip a (M^2) (factor M z*m) (z^2) ((colDot n S)^2, Oracle.perp n S) +
    4 * D^2 * cosh (a*z) * Oracle.perp n S

theorem bill_bound (j : ℕ) {m D : ℝ} {n : Fin (j+1) → ℝ} (hn : colSq n = 1)
    (hm : 0 ≤ m) (hz : 0 < z) (hM : 0 < M) (a : ℝ) :
    Integrable (bill a z M m D n) (gaussian 0) ∧
    (∫ S, bill a z M m D n S ∂gaussian 0) ≤
      (4/z * a^2 * (16*Window.front a (M^2) (factor M z*m))^2) *
        (∫ d, exp (d/4) ∂chiSqLaw j) + 4*j*D^2*cosh (a*z) := by
  have hp : 0 ≤ factor M z * m := by unfold factor; positivity
  obtain ⟨hi,h⟩ := Window.projected_strip_bound j a (M^2) hp hz (Real.sqrt_sq hz.le).ge n hn
  have hj := (Oracle.perp_integrable n hn).const_mul (4 * D^2 * cosh (a*z))
  refine ⟨hi.add hj,?_⟩
  unfold bill
  rw [integral_add hi hj,integral_const_mul,Oracle.perp_integral n hn]
  exact add_le_add h (le_of_eq (by push_cast; ring))

/-- Appendix G, `eq:fisher`. The two posterior comparisons give a
pointwise integrable envelope, for every possible sign of the test difference. -/
theorem contribution {m D V δ H h : ℝ} (hn : colSq n = 1) (S : Fin k → ℝ)
    (ha : 0 < a) (hz : 0 < z) (hM : z ≤ M) (hM' : z+1/2 < (1-δ^2/2)*M)
    (hm : 0 ≤ m) (hδ : δ ≤ 1/16) (hV : V ≤ δ^2) (hp : 0 ≤ H)
    (hh : |h| ≤ 1) (hθ : θ ≤ M)
    (hs : (|colDot n S| ≤ θ ∧ 0 ≤ h) ∨ (θ ≤ |colDot n S| ∧ h ≤ 0))
    (ht : exp (a*M)*|θ-z| ≤ m*(1+Oracle.perp n S)*exp (a*(M+δ*√(Oracle.perp n S))))
    (hH : |colDot n S| ≤ M → |H-cosh (a*|colDot n S|)| ≤
      a^2*(m*(1+Oracle.perp n S)*exp (a*(M+δ*√(Oracle.perp n S)))))
    (hj : z ≤ (1-V/2)*|colDot n S|-D*√(Oracle.perp n S) → cosh (a*z) ≤ H) :
    max 0 (h*(H-cosh (a*z))) ≤ bill a z M m D n S := by
  have hm' := hz.trans_le hM
  have hd := (Oracle.perp_mem n S hn).1
  have h₁ := Window.strip_nonneg a (M^2) (z^2) (show 0 ≤ factor M z*m by unfold factor; positivity)
    ((colDot n S)^2) hd
  have h₂ : 0 ≤ 4*D^2*cosh (a*z)*Oracle.perp n S :=
    mul_nonneg (mul_nonneg (by positivity) (cosh_pos _).le) hd
  have hn' := add_nonneg h₁ h₂
  refine max_le hn' ?_
  rcases le_or_gt (h*(H-cosh (a*z))) 0 with hlo|hhi
  · exact hlo.trans hn'
  have hg : (|colDot n S| ≤ θ ∧ cosh (a*z) < H) ∨
      (θ ≤ |colDot n S| ∧ H < cosh (a*z)) := by
    rcases hs with ⟨ht',hh'⟩|⟨ht',hh'⟩
    · exact .inl ⟨ht',sub_pos.mp (pos_of_mul_pos_right hhi hh')⟩
    exact .inr ⟨ht',lt_of_not_ge (fun hl => hhi.not_ge
      (mul_nonpos_of_nonpos_of_nonneg hh' (sub_nonneg.mpr hl)))⟩
  have hb : h*(H-cosh (a*z)) ≤ |H-cosh (a*z)| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hh)
  unfold bill
  rcases le_or_gt |colDot n S| M with hr|hr
  · have hw := near ha hz hM ⟨abs_nonneg _,hr⟩ hm (sqrt_nonneg (Oracle.perp n S)) hδ
      (by rw [Real.sq_sqrt hd]; exact ht) (H:=H) (θ:=θ)
      (by rw [Real.sq_sqrt hd]; exact hH hr) hg
    rw [sq_abs,Real.sq_sqrt hd] at hw
    exact hb.trans (hw.trans (le_add_of_nonneg_right h₂))
  have hx := (hg.resolve_left (fun h => hr.not_ge (h.1.trans hθ))).2
  have hl := lt_of_not_ge (fun h => hx.not_ge (hj h))
  have hv : 0 < 1-δ^2/2 := pos_of_mul_pos_left (by linarith : 0 < (1-δ^2/2)*M) hm'.le
  have hD : 1/2 < D*√(Oracle.perp n S) := by
    linarith only [hl,hM',mul_le_mul_of_nonneg_right hV (abs_nonneg (colDot n S)),
      mul_lt_mul_of_pos_left hr hv]
  have hq := pow_le_pow_left₀ (by norm_num) hD.le 2
  rw [mul_pow,Real.sq_sqrt hd] at hq
  refine hb.trans (le_trans ?_ (le_add_of_nonneg_left h₁))
  rw [abs_of_neg (sub_neg.mpr hx)]
  linarith only [hp,mul_le_mul_of_nonneg_right hq (cosh_pos (a*z)).le]
end CLRT.Fisher.Posterior
