module

public import CLRT.FisherWeightedCosh
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

private theorem projected_le (hA : |A| ≤ |a|) (hX : X^2 = A^2*y) (hy : 0 ≤ y)
    (hy' : y ≤ C) : |X| ≤ |a| * √C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,hX,mul_pow,sq_abs,sq_sqrt (hy.trans hy')]
  exact mul_le_mul (sq_le_sq.mpr hA) hy' hy (sq_nonneg _)

private theorem displacement (he : 0 ≤ e) (hr : |r| ≤ 1)
    (hδ : |δ| ≤ |a| * e) (hX : |X+r*δ| ≤ |a| * √C)
    (hw : 16*(e^2+√C * |r| * e) ≤ W) :
    X^2-(X+r*δ)^2 ≤ a^2*(W/4) := by
  have h₁ : (r*δ)^2 ≤ a^2*e^2 := by
    rw [← mul_pow,sq_le_sq,abs_mul,abs_mul,abs_of_nonneg he]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hδ
  have h₂ : -(X+r*δ)*(r*δ) ≤ a^2*(√C * |r| * e) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg,abs_mul]
    refine (mul_le_mul hX (mul_le_mul_of_nonneg_left hδ (abs_nonneg _))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← sq_abs a]
    ring
  have h₃ : e^2+2*(√C * |r| * e) ≤ W/4 := by
    linarith [sq_nonneg e,show 0 ≤ √C * |r| * e by positivity]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg a)]

private theorem positive_blend (hC : 0 ≤ C) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hδ : |δ| ≤ |a| * e) (hd' : δ^2 ≤ a^2*d/128) (hX : |X| ≤ |a| * √C)
    (hw : 16*(e^2+√C * |r| * e) ≤ W) :
    blend r X δ - cosh X ≤ a^2 * (W*cap a C d)/8 := by
  have h₁ := sq_le_sq.mpr (show |δ| ≤ |a*e| by rwa [abs_mul,abs_of_nonneg he])
  rw [mul_pow] at h₁
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hX (abs_nonneg r))
    hδ (abs_nonneg _) (by positivity)
  rw [show |r| * (|a| * √C) * (|a| * e) = a^2*(√C * |r| * e) by rw [← sq_abs a];ring] at h₂
  have h₃ : e^2/2+√C * |r| * e ≤ W/8 := by
    linarith [sq_nonneg e,show 0 ≤ √C * |r| * e by positivity]
  refine (blend_difference r X δ).trans ?_
  rw [show a^2 * (W*cap a C d)/8 = a^2*(W/8)*cap a C d by ring]
  exact mul_le_mul (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg a)])
    (cap_bound hC hd hX hd') (exp_pos _).le
    (mul_nonneg (sq_nonneg _) (by linarith [sq_nonneg e,show 0 ≤ √C * |r| * e by positivity]))

/-- The signed likelihood comparison on a reflected pair of directions
of unequal nonnegative weights in `eq:fisher`. -/
theorem weighted_scalar (ha : a ≠ 0) (hA : |a|/2 ≤ |A|) (hA' : |A| ≤ |a|)
    (hX : X^2 = A^2 * y) (hy : 0 ≤ y) (hd : 0 ≤ d) (hc : 0 ≤ c) (hc' : c ≤ C)
    (hY : Y ≤ c) (hw : c-Y ≤ W) (he : 0 ≤ e) (hr : |r| ≤ 1)
    (hδ : |δ| ≤ |a| * e) (hδ' : δ^2 ≤ a^2*d/128)
    (he' : 16*(e^2+√C * |r| * e) ≤ W)
    (hh : |h| ≤ 1) (hs : h*(y-Y) ≤ 0) (hp : 0 < h*(blend r X δ-cosh (A*√c))) :
    |y-c| ≤ W*cap a C d ∧ h*(blend r X δ-cosh (A*√c)) ≤ a^2 * (W*cap a C d) := by
  have hw₀ := (sub_nonneg.mpr hY).trans hw
  have hcap := cap_one (a := a) (hc.trans hc') hd
  have h₀ : W ≤ W*cap a C d := le_mul_of_one_le_right hw₀ hcap
  have h₁ : a^2/4 ≤ A^2 := by
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ |a|/2) hA 2
    rw [div_pow,sq_abs,sq_abs] at h'
    linarith
  have h₂ := sq_le_sq.mpr hA'
  have hZ : (A*√c)^2=A^2*c := by rw [mul_pow,sq_sqrt hc]
  have hZ' := projected_le hA' hZ hc hc'
  have ha' := sq_pos_of_ne_zero ha
  rcases mul_pos_iff.mp hp with ⟨hp₁,hp₂⟩|⟨hp₁,hp₂⟩
  · have hy' : y ≤ c := le_trans (show y ≤ Y from sub_nonpos.mp
      (nonpos_of_mul_nonpos_right hs hp₁)) hY
    have hgap := cosh_square_gap (A*√c) X (sq_le_sq.mp (by
      rw [hX,hZ];exact mul_le_mul_of_nonneg_left hy' (sq_nonneg A)))
    have hpert := positive_blend (hc.trans hc') he hd hδ hδ'
      (projected_le hA' hX hy (hy'.trans hc')) he'
    rw [hX,hZ] at hgap
    have hgap' : a^2/8*(c-y) ≤ cosh (A*√c)-cosh X := by
      linarith only [hgap,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hy')]
    constructor
    · rw [abs_of_nonpos (sub_nonpos.mpr hy')]
      apply le_of_mul_le_mul_left _ ha'
      linarith only [hp₂,hgap',hpert]
    · refine (mul_le_of_le_one_left hp₂.le (abs_le.mp hh).2).trans ?_
      linarith only [hpert,hgap',mul_nonneg ha'.le (sub_nonneg.mpr hy'),hp₂]
  · have hy' : Y ≤ y := sub_nonneg.mp (nonneg_of_mul_nonpos_right hs hp₁)
    have hbl := blend_lower hr X δ
    have hlt := cosh_lt_cosh.mp (hbl.trans_lt (sub_neg.mp hp₂))
    have hsq := sq_le_sq.mpr hlt.le
    rw [hZ] at hsq
    have hΔ := displacement he hr hδ (hlt.le.trans hZ') he'
    rw [hX] at hΔ
    constructor
    · rw [abs_le]
      refine ⟨by linarith only [h₀,hw,hy'],?_⟩
      rcases le_total y c with h'|h'
      · exact (sub_nonpos.mpr h').trans (hw₀.trans h₀)
      apply le_of_mul_le_mul_left _ ha'
      linarith only [hΔ,hsq,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h'),
        mul_le_mul_of_nonneg_left h₀ ha'.le]
    · refine (mul_le_mul_of_nonpos_right (abs_le.mp hh).1 hp₂.le).trans ?_
      refine (by linarith only [hbl] : -1*(blend r X δ-cosh (A*√c)) ≤
        cosh (A*√c) - cosh (X+r*δ)).trans ((cosh_square_upper _ _ hlt.le).trans ?_)
      have hs' : ((A*√c)^2-(X+r*δ)^2)/2 ≤ a^2*W := by
        rw [hZ]
        linarith only [hΔ,mul_le_mul_of_nonneg_left (show c-y ≤ W by linarith)
          (sq_nonneg A),mul_le_mul_of_nonneg_right h₂ hw₀,mul_nonneg ha'.le hw₀]
      have heA := cap_bound (hc.trans hc') hd hZ' (show (0:ℝ)^2 ≤ a^2*d/128 by
        rw [zero_pow (by decide)]; positivity)
      rw [abs_zero,add_zero] at heA
      rw [← mul_assoc]
      exact mul_le_mul hs' heA (exp_pos _).le (mul_nonneg ha'.le hw₀)

end CLRT.Fisher

