module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic propagation near a direction attaining high power

For the low-dimensional upper bounds in `sec:fisher`, restrict the
complex gain to one great circle. A strip estimate followed by Schwarz's
lemma controls its variation on a real neighborhood.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric Asymptotics
namespace CLRT.DirectionUpper

variable {f : ℂ → ℂ} {D H M : ℝ}

private theorem horizontal (hf : Differentiable ℂ f) (hh : 0 < H) (hd : 0 < D)
    (hm : 0 ≤ M) (hr : ∀ z : ℂ, z.im = 0 → ‖f z‖ ≤ M)
    (hb : ∀ z : ℂ, z.im ∈ Icc (0:ℝ) H → ‖f z‖ ≤ M*Real.exp (D*H))
    {z : ℂ} (hz : z.im ∈ Icc (0:ℝ) H) : ‖f z‖ ≤ M*Real.exp (D*z.im) := by
  let g := fun w : ℂ => f w * Complex.exp (Complex.I * (D:ℂ) * w)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he (w : ℂ) : ‖g w‖ = ‖f w‖ / Real.exp (D*w.im) := by
    simp [g,Complex.norm_exp,Complex.mul_re,Complex.mul_im,Real.exp_neg,
      div_eq_mul_inv]
  rw [← div_le_iff₀ (Real.exp_pos _),← he]
  refine PhragmenLindelof.horizontal_strip hg.diffContOnCl ?_ ?_ ?_ hz.1 hz.2
  · refine ⟨0,div_pos Real.pi_pos (by linarith),0,isBigO_iff.mpr ⟨M*Real.exp (D*H),?_⟩⟩
    apply Eventually.filter_mono inf_le_right
    apply eventually_principal.mpr
    intro w hw
    change w.im ∈ Ioo 0 H at hw
    simp only [zero_mul,Real.exp_zero,norm_one,mul_one,he]
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact (hb w (Ioo_subset_Icc_self hw)).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (mul_nonneg hd.le hw.1.le)))
  · intro w hw
    simpa only [he,hw,mul_zero,Real.exp_zero,div_one] using hr w hw
  · intro w hw
    rw [he,hw,div_le_iff₀ (Real.exp_pos _)]
    exact hb w ⟨hh.le.trans_eq hw.symm,hw.le⟩

private theorem both_sides (hf : Differentiable ℂ f) (hh : 0 < H) (hd : 0 < D)
    (hm : 0 ≤ M) (hr : ∀ t : ℝ, ‖f t‖ ≤ M)
    (hb : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M*Real.exp (D*H))
    {z : ℂ} (hz : |z.im| ≤ H) : ‖f z‖ ≤ M*Real.exp (D*|z.im|) := by
  have h₀ (w : ℂ) (hw : w.im = 0) : ‖f w‖ ≤ M := by
    have he : (w.re:ℂ) = w := Complex.ext rfl (by simp [hw])
    exact he ▸ hr w.re
  rcases le_total 0 z.im with hp|hp
  · rw [abs_of_nonneg hp] at hz ⊢
    exact horizontal hf hh hd hm h₀
      (fun w hw => hb w (by rw [abs_of_nonneg hw.1];exact hw.2)) ⟨hp,hz⟩
  · rw [abs_of_nonpos hp] at hz ⊢
    have ht := horizontal (f := fun w => f (-w)) (by fun_prop) hh hd hm
      (fun w hw => h₀ _ (by simp [hw]))
      (fun w hw => hb _ (by simp [abs_of_nonneg hw.1,hw.2])) (z := -z)
      (by rw [Complex.neg_im];exact ⟨neg_nonneg.mpr hp,hz⟩)
    simpa only [neg_neg,Complex.neg_im] using ht

def factor := 4 * (Real.exp 1 + 1)

theorem factor_one : 1 < factor := by
  unfold factor
  linarith [Real.exp_pos 1]

/-- Along any single complex great circle, the gain varies by at most
a quarter of the common real bound on angles at most 1/(factor D). -/
theorem close_on_circle (hf : Differentiable ℂ f) (hh : 0 < H) (hd : 0 < D)
    (hs : 1 ≤ D*H) (hm : 0 ≤ M) (hr : ∀ t : ℝ, ‖f t‖ ≤ M)
    (hb : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M*Real.exp (D*H))
    {t : ℝ} (ht : |t| ≤ 1/(factor*D)) : ‖f t - f 0‖ ≤ M/4 := by
  have hk := zero_lt_one.trans factor_one
  have hx : 1/D ≤ H := (div_le_iff₀' hd).mpr hs
  have hm' : MapsTo f (ball 0 (1/D)) (closedBall (f 0) (M * (Real.exp 1+1))) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    have hu := (Complex.abs_im_le_norm z).trans hz.le
    rw [mem_closedBall,dist_eq_norm_sub,mul_add,mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by simpa using hr 0))
    exact (both_sides hf hh hd hm hr hb (hu.trans hx)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_div_iff₀' hd).mp hu)) hm)
  have ht' : (t:ℂ) ∈ ball 0 (1/D) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans_lt (one_div_lt_one_div_of_lt hd (lt_mul_of_one_lt_left hd factor_one))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hm' ht'
  rw [dist_eq_norm_sub,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at h
  apply (h.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq
  unfold factor
  field_simp
end CLRT.DirectionUpper
