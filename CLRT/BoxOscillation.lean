module

public import CLRT.BoxKernel
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-!
# From complex bounds to real box errors in Appendix C

A single complex line moves the three Gram entries together. The Schwarz
estimate on that line is uniform in the number and locations of atoms
of the prior.
-/

@[expose] public section
noncomputable section
open Metric Filter Set Topology
namespace CLRT.Scale

private def segment (x y δ : ℝ) (t : ℂ) : ℂ :=
  x + t * (↑((y-x)/δ) : ℂ)

private theorem seg_bound {δ x y : ℝ} (hδ : 0 < δ) (h : |y-x| ≤ δ) {t : ℂ}
    (ht : t ∈ ball (0:ℂ) 1) : ‖segment x y δ t‖ ≤ |x|+1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_pos hδ]
  apply add_le_add_right
  exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hδ).mpr h)).trans
    (mem_ball_zero_iff.mp ht).le

private theorem seg_end (x y : ℝ) {δ : ℝ} (hδ : 0 < δ) : segment x y δ δ = y := by
  rw [segment,← Complex.ofReal_mul,← Complex.ofReal_add,mul_div_cancel₀ _ hδ.ne',add_sub_cancel]


/-- The three independent Gram entries in `eq:swap`. -/
def entryX (p : Data) : ℝ := p.2 + p.1.2^2/p.1.1

structure Neighborhood (p x : Data) (δ : ℝ) : Prop where
  z : |x.1.2-p.1.2| ≤ δ
  q : |x.1.1-p.1.1| ≤ δ
  gram : |entryX x-entryX p| ≤ δ

structure Interior (p : Data) (A b : ℝ) : Prop where
  gram : |entryX p|+1 ≤ (1+b)*A^2
  q : |p.1.1|+1 ≤ (1+b)*A^2
  z : |p.1.2|+1 ≤ b*A^2

private theorem schwarz_box (n : ℕ) (μ : FinitePrior Alt) {A b D δ : ℝ}
    {p x : Data} (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hp : 0 < p.1.1) (hd : 0 ≤ p.2) (hx : 0 < x.1.1) (hdx : 0 ≤ x.2)
    (hb : Interior p A b) (hs : Neighborhood p x δ)
    (hu : ∀ X Q Z : ℂ, ‖X‖ ≤ (1+b)*A^2 → ‖Q‖ ≤ (1+b)*A^2 → ‖Z‖ ≤ b*A^2 →
      ‖mixComplex n μ X Q Z‖ ≤ D) :
    |mixAt n μ x - mixAt n μ p| ≤ (2*D)*δ := by
  let f := fun t : ℂ => mixComplex n μ (segment (entryX p) (entryX x) δ t)
    (segment p.1.1 x.1.1 δ t) (segment p.1.2 x.1.2 δ t)
  have hf : Differentiable ℂ f := by
    unfold f
    apply mixComplex_diff <;> unfold segment <;> fun_prop
  have h (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) : ‖f t‖ ≤ D :=
    hu _ _ _ ((seg_bound hδ.1 hs.gram ht).trans hb.gram)
      ((seg_bound hδ.1 hs.q ht).trans hb.q) ((seg_bound hδ.1 hs.z ht).trans hb.z)
  have hm : MapsTo f (ball 0 1) (closedBall (f 0) (2*D)) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h t ht) (h 0 (mem_ball_self one_pos)))
  have he : (δ:ℂ) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hδ.1.le]
    exact hδ.2
  have hv := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hm he
  have h₀ : f 0 = ↑(mixAt n μ p) := by
    simp only [f,segment,zero_mul,add_zero,entryX]
    exact mixComplex_real _ _ hp hd
  have h₁ : f δ = ↑(mixAt n μ x) := by
    simp only [f,seg_end _ _ hδ.1,entryX]
    exact mixComplex_real _ _ hx hdx
  rwa [h₁,h₀,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    div_one,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hδ.1.le] at hv


/-- The uniform box error used in `eq:tiny`. -/
theorem box_oscillation (n : ℕ) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2/(2*τ)) / A^((n+2)+4) ≤ N (0 : Fin (n+2)) A μ →
      ∀ p x : Data, 0 < p.1.1 → 0 ≤ p.2 → 0 < x.1.1 → 0 ≤ x.2 →
        Interior p A b → Neighborhood p x (Real.exp (-(3*η/2)*A^2)) →
        |mixAt n μ x - mixAt n μ p| ≤ N (0 : Fin (n+2)) A μ * Real.exp (-(3*η/4)*A^2) := by
  obtain ⟨b,hb,hg⟩ := mixComplex_growth n hη hτ
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_mul_atTop
      (by positivity : 0 < 5*η/8))
  refine ⟨b,hb,?_⟩
  filter_upwards [hg,ht.eventually (eventually_ge_atTop 2),eventually_gt_atTop (0:ℝ)]
    with A hA h₂ ha
  intro μ hN p x hp hd hx hdx hi hs
  have hδ : Real.exp (-(3*η/2)*A^2) ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (by positivity)) (sq_pos_of_pos ha))⟩
  apply (schwarz_box n μ hδ hp hd hx hdx hi hs (hA μ hN)).trans
  let C := N (0 : Fin (n+2)) A μ
  have hC : 0 < C := N_pos _ ha _
  change 2 ≤ Real.exp (5*η/8*A^2) at h₂
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
    (mul_nonneg hC.le (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end CLRT.Scale
