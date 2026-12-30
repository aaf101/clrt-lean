module

public import CLRT.SwapCosh
public import CLRT.CriticalZeroDefs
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

/-- A common majorant for the two hyperbolic terms in `sec:fisher`. -/
def cap (a C d : ℝ) := exp (a^2/8 + 16*C + d/32)

theorem cap_one (hc : 0 ≤ C) (hd : 0 ≤ d) : 1 ≤ cap a C d :=
  one_le_exp_iff.mpr (by positivity)

private theorem cosh_exp (x : ℝ) : cosh x ≤ exp |x| := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self x),exp_le_exp.mpr (neg_le_abs x)]

private theorem cosh_gap (hA : |a|/2 ≤ |A|) (hy : 0 ≤ y) (hc : y ≤ c) :
    a^2/8 * (c-y) ≤ cosh (A*√c) - cosh (A*√y) := by
  have hc' := hy.trans hc
  let u := |A| * √c
  let w := |A| * √y
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have h : w ≤ u := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hc) (abs_nonneg A)
  have h₁ : 0 ≤ (u+w)/2 := by positivity
  have h₂ : 0 ≤ (u-w)/2 := by linarith
  have hs := mul_le_mul (self_le_sinh_iff.mpr h₁) (self_le_sinh_iff.mpr h₂)
    h₂ (h₁.trans (self_le_sinh_iff.mpr h₁))
  have h₃ := cosh_add ((u+w)/2) ((u-w)/2)
  have h₄ := cosh_sub ((u+w)/2) ((u-w)/2)
  rw [show (u+w)/2+(u-w)/2 = u by ring] at h₃
  rw [show (u+w)/2-(u-w)/2 = w by ring] at h₄
  have he : (u^2-w^2)/2 ≤ cosh u - cosh w := by linarith only [h₃,h₄,hs]
  unfold u w at he
  rw [mul_pow,mul_pow,sq_sqrt hc',sq_sqrt hy,sq_abs,
    ← abs_of_nonneg (sqrt_nonneg c), ← abs_of_nonneg (sqrt_nonneg y),
    ← abs_mul,← abs_mul,cosh_abs,cosh_abs] at he
  have hA' : a^2/4 ≤ A^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |a|/2) hA 2
    rw [div_pow,sq_abs,sq_abs] at hh
    linarith only [hh]
  linarith only [he,mul_le_mul_of_nonneg_right hA' (sub_nonneg.mpr hc)]

private theorem cosh_cap (hA : |A| ≤ |a|) (hy : 0 ≤ y) (hy' : y ≤ C)
    (hd : 0 ≤ d) (hδ : δ^2 ≤ a^2*d/128) :
    cosh (A*√y) * cosh δ ≤ cap a C d := by
  refine (mul_le_mul (cosh_exp _) (cosh_exp _) (cosh_pos _).le (exp_pos _).le).trans ?_
  rw [cap,← exp_add,exp_le_exp,abs_mul,abs_of_nonneg (sqrt_nonneg y)]
  have h₁ : |A| * √y ≤ a^2/16+4*y := by
    have h := sq_nonneg (|a|-8*√y)
    rw [sub_sq,sq_abs,mul_pow,sq_sqrt hy] at h
    linarith [mul_le_mul_of_nonneg_right hA (sqrt_nonneg y)]
  have h₂ : |δ| ≤ a^2/16+d/32 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (2*a^2-d)]
  linarith

private theorem cosh_perturb {u : ℝ} (hA : |A| ≤ |a|) (hy : 0 ≤ y) (hy' : y ≤ C)
    (hd : 0 ≤ d) (hδ : δ^2 ≤ a^2*d/128) (hδ' : δ^2 ≤ a^2*u) :
    cosh (A*√y) * (cosh δ - 1) ≤ a^2*u * cap a C d := by
  have he : cosh δ - 1 ≤ a^2*u * cosh δ :=
    (ABC.cosh_upper_sq δ).trans (mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg δ]) (cosh_pos δ).le)
  refine (mul_le_mul_of_nonneg_left he (cosh_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cosh_cap hA hy hy' hd hδ) ((sq_nonneg δ).trans hδ')

private theorem cosh_dist (hA : |A| ≤ |a|) (hy : 0 ≤ y) (hc : y ≤ c)
    (hc' : c ≤ C) (hd : 0 ≤ d) :
    cosh (A*√c) - cosh (A*√y) ≤ a^2 * cap a C d * (c-y) := by
  have hC := (hy.trans hc).trans hc'
  have hh := Swap.cosh_lipschitz hA (C := C/2) (y := c) (Y := y)
    ⟨hy.trans hc,by linarith⟩ ⟨hy,by linarith⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_of_nonneg (sub_nonneg.mpr hc)] at hh
  refine ((le_abs_self _).trans hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg a)) (sub_nonneg.mpr hc))
  have h := sq_nonneg (|a|-8*√C)
  rw [sub_sq,sq_abs,mul_pow,sq_sqrt hC] at h
  linarith

/-- Paired conditional likelihood after reflecting the perpendicular
component. The centering constant depends only on the conditioning value. -/
def centered (A c y δ : ℝ) := cosh (A*√y) * cosh δ - cosh (A*√c)

/-- `sec:fisher`, uniform direction prior. A positive contribution is
confined to a short interval directly below the squared axial cutoff. -/
theorem paired_scalar {h Y W : ℝ} (ha : a ≠ 0) (hA : |a|/2 ≤ |A|) (hA' : |A| ≤ |a|)
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hc : c ≤ C) (hY : Y ≤ c) (hw : c-Y ≤ W)
    (hδ : δ^2 ≤ a^2*d/128) (hδ' : δ^2 ≤ a^2*(W/8))
    (hh : |h| ≤ 1) (hs : h*(y-Y) ≤ 0) (hp : 0 < h * centered A c y δ) :
    y ≤ c ∧ c-y ≤ W * cap a C d ∧ h * centered A c y δ ≤ a^2 * (W * cap a C d) := by
  have hw' := (sub_nonneg.mpr hY).trans hw
  have hh' := abs_le.mp hh
  rcases mul_pos_iff.mp hp with ⟨hh₀,hp₀⟩|⟨hh₀,hp₀⟩
  · have h₁ : y ≤ c := le_trans (show y ≤ Y from sub_nonpos.mp
      (nonpos_of_mul_nonpos_right hs hh₀)) hY
    have h₂ := cosh_gap hA hy h₁
    have h₃ := cosh_perturb hA' hy (h₁.trans hc) hd hδ hδ'
    have h₄ : 0 ≤ a^2*W*cap a C d := mul_nonneg (mul_nonneg (sq_nonneg _) hw') (exp_pos _).le
    refine ⟨h₁,?_,(mul_le_of_le_one_left hp₀.le hh'.2).trans ?_⟩
    · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ha)
      unfold centered at hp₀
      linarith only [hp₀,h₂,h₃]
    · unfold centered
      linarith only [h₂,h₃,h₄,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h₁)]
  · have h₁ : Y ≤ y := sub_nonneg.mp
      (nonneg_of_mul_nonpos_right hs hh₀)
    have h₂ : cosh (A*√y) ≤ cosh (A*√y) * cosh δ :=
      le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
    have h₃ : y ≤ c := by
      by_contra! hlt
      have hh : cosh (A*√c) ≤ cosh (A*√y) := by
        rw [cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg c),
          abs_of_nonneg (sqrt_nonneg y)]
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlt.le) (abs_nonneg _)
      unfold centered at hp₀
      linarith only [h₂,hh,hp₀]
    have h₄ : c-y ≤ W := by linarith
    refine ⟨h₃,h₄.trans (le_mul_of_one_le_right hw' (cap_one ((hy.trans h₃).trans hc) hd)),?_⟩
    refine (mul_le_mul_of_nonpos_right hh'.1 hp₀.le).trans ?_
    have h₅ := cosh_dist hA' hy h₃ hc hd
    have h₆ := mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ a^2 * cap a C d by unfold cap; positivity)
    unfold centered
    linarith only [h₂,h₅,h₆]

end CLRT.Fisher

