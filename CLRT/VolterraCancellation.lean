module

public import CLRT.VolterraMain
public import CLRT.AngularDensityBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient cancellation on the common segment in `lem:flat`

Transform back to the density coefficients after solving the infinite
system. Only finite sums are exchanged with integrals in this step.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric CLRT.Kummer
open Finset (range mem_range)
namespace CLRT.Volterra

/-- The convolution contribution to the angular coefficient of
order n at original scale L-y and lag r. -/
def lagCoeff (F : ℂ → ℂ) (s L c : ℂ) (w : ℕ → ℝ → ℂ)
    (n : ℕ) (y r : ℝ) :=
  act (entry s (L-y)) (fun m => kernel_M F s (L-y) c m r * w m y) n

private def rhs (F : ℂ → ℂ) (s L c : ℂ) (w : ℕ → ℝ → ℂ) (x t : ℝ) (n : ℕ) :=
  ∑ m ∈ range (n+1), rawEntry F s L c n m x t * w m (t*x)

variable {F : ℂ → ℂ} {s L c ω : ℂ} {w : ℕ → ℝ → ℂ} {d x t R A : ℝ}

private theorem rhs_eq (F : ℂ → ℂ) (s L c : ℂ) (w : ℕ → ℝ → ℂ) (x t : ℝ) :
    rhs F s L c w x t =
      act (transport s (L-x) (↑((1-t)*x):ℂ))
        (fun m => kernel_M F s (L-↑(t*x)) c m ↑((1-t)*x) * w m (t*x)) := by
  funext n
  unfold rhs act rawEntry
  push_cast
  simp only [mul_assoc]

private theorem rhs_transform (hL : d < L.re) (hx : x ∈ Icc 0 d)
    (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    act (entry s (L-x)) (rhs F s L c w x t) n =
      lagCoeff F s L c w n (t*x) ((1-t)*x) := by
  have hl : 0 < (L-x).re := by simp; linarith [hx.2]
  have he : L-x+↑((1-t)*x) = L-↑(t*x) := by push_cast; ring
  have hr : 0 < (L-x+↑((1-t)*x)).re := by
    rw [he,Complex.sub_re,Complex.ofReal_re]
    exact sub_pos.mpr ((scaled_mem hx ht).2.trans_lt hL)
  rw [rhs_eq,transport_act hl hr,he]
  rfl

private theorem rhs_continuous (hA : 0 ≤ A) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) (hR : d < R) (hL : d < L.re)
    (hw : ∀ m, ContinuousOn (w m) (Icc 0 d)) (hx : x ∈ Icc 0 d) (n : ℕ) :
    ContinuousOn (fun t => rhs F s L c w x t n) (Icc 0 1) := by
  apply continuousOn_finsetSum
  intro m _
  exact ((rawEntry_continuous hA hf hF hR hL s c n m).comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)).mul
    ((hw m).comp (continuous_id'.mul continuous_const).continuousOn
      (fun _ ht => scaled_mem hx ht))

private theorem equation_rhs (n : ℕ) (he : Equation F s L c ω w n x) :
    M (s+n) ((L-x)*c/2) * w n x =
      -(x:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * rhs F s L c w x t n := by
  unfold Equation at he
  unfold rhs rawEntry
  push_cast at he
  exact he

private theorem finite_transform {b : ℝ → ℕ → ℂ}
    (hω : 0 < ω.re) (hb : ∀ m, ContinuousOn (fun t => b t m) (Icc 0 1))
    (A : ℕ → ℕ → ℂ) (y : ℂ) (n : ℕ) :
    act A (fun m => y * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * b t m) n =
      y * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * act A (b t) n := by
  unfold act
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_left_comm _ y,← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr (fun _ _ => mul_left_comm _ _ _)
  · exact fun m _ => weighted_integrable hω (continuousOn_const.mul (hb m))

/-- `lem:flat`. At total lag x the original density and the integrated
correction cancel at every power of the common argument. -/
theorem coefficient_cancellation (hd : d < 1) (hL : d < L.re)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1)) (hω : 0 < ω.re)
    (hw : ∀ m, ContinuousOn (w m) (Icc 0 d)) (hx : x ∈ Icc 0 d)
    (he : ∀ m, Equation F s L c ω w m x) (n : ℕ) :
    B s (L-x) c (fun m => w m x) n +
      (x:ℂ) * (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) *
        lagCoeff F s L c w n (t*x) ((1-t)*x)) = 0 := by
  obtain ⟨R,hR,h₁⟩ := exists_between hd
  have hs := closedBall_subset_ball h₁ (x := (0:ℂ))
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hs)
  have ha := (norm_nonneg _).trans (hA 0 (mem_closedBall_self (hx.1.trans (hx.2.trans hR.le))))
  have hc := rhs_continuous (s := s) (c := c) ha (hf.mono (ball_subset_closedBall.trans hs))
    (fun _ hz => hA _ (ball_subset_closedBall hz)) hR hL hw hx
  have eq : (fun m : ℕ => M (s+m) ((L-x)*c/2) * w m x) =
      (fun m => -(x:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * rhs F s L c w x t m) :=
    funext (fun m => equation_rhs _ (he m))
  rw [B,eq,finite_transform (b := rhs F s L c w x) hω hc,neg_mul,
    neg_add_eq_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [rhs_transform hL hx ht]

end CLRT.Volterra

namespace CLRT.Volterra

/-- `lem:flat` up to the termwise cancellation. A single family of
weights has the required parameter and index bounds, and the density
coefficients after grouping the total lag cancel for all orders. -/
theorem cancelling_weights {F : ℂ → ℂ} {c d ν ε : ℝ}
    (L : ℝ) (hc : 1 < c) (hd : d ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (he : 0 < ε)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (h₀ : F 0 = (ν:ℂ)*c/2) (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    ∃ U s w, Branch U s c L ∧ Solution U F s w c d ν ε ∧
      ∀ z ∈ U, d < z.re ∧ ∀ x ∈ Icc 0 d, ∀ n : ℕ,
        B (s z) (z-x) c (fun m => w z m x) n + (x:ℂ) * (∫ t in (0:ℝ)..1,
          (t:ℂ)^(exponent ν z-1) * lagCoeff F (s z) z c (w z) n (t*x) ((1-t)*x)) = 0 := by
  obtain ⟨V,s,w,hb,hw⟩ := volterra L hc hd hν he hf h₀ hr
  let U := V ∩ {z : ℂ | d < z.re}
  have ho : IsOpen U := hb.opened.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hu : U ⊆ V := inter_subset_left
  have hi : scales L ⊆ U := by
    refine subset_inter hb.contains ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hd.2.trans_le ht.1
  have hs : Solution U F s w c d ν ε := by
    obtain ⟨B,hB,hb'⟩ := hw.growth
    exact ⟨fun _ hz => hw.cont _ (hu hz),fun n x hx => (hw.analytic n x hx).mono hu,
      fun _ hz => hw.real _ (hu hz),fun _ hz => hw.initial _ (hu hz),
      ⟨B,hB,fun _ hz => hb' _ (hu hz)⟩,fun _ hz => hw.equation _ (hu hz)⟩
  refine ⟨U,s,w,hb.restrict ho hi hu,hs,?_⟩
  intro z hz
  have hp : 0 < (exponent ν z).re := by
    have hz₀ : 0 < z.re := hd.1.trans hz.2
    rw [exponent,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    positivity
  exact ⟨hz.2,fun x hx => coefficient_cancellation hd.2 hz.2 hf hp (hs.cont z hz) hx
    (fun m => hs.equation z hz m x hx)⟩

end CLRT.Volterra
