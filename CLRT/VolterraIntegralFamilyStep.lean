module

public import CLRT.VolterraIntegral
public import CLRT.VolterraWeightedAnalytic
import Mathlib.Tactic.Positivity

/-!
# A holomorphic family of scalar Volterra steps

All parameters share the same exponential weight in the fixed point
equation. A positive lower bound for the real part of the exponent
gives a common integrable majorant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate
namespace CLRT.Volterra

/-- Common bounds for the first row of `eq:volterra`. The exponent
and kernel vary holomorphically with z. -/
structure ScalarControl (U : Set ℂ) (ω : ℂ → ℂ) (H : ℂ → ℝ → ℝ → ℂ)
    (d a B W q : ℝ) : Prop where
  isOpen : IsOpen U
  hd : 0 ≤ d
  ha : 0 < a
  hB : 0 ≤ B
  hq : q ∈ Ico (0:ℝ) 1
  omega : AnalyticOnNhd ℂ ω U
  lower : ∀ z ∈ U, a ≤ (ω z).re
  upper : ∀ z ∈ U, ‖ω z‖ ≤ W
  ratio : ∀ z ∈ U, ‖ω z‖ / (1 + (ω z).re) ≤ q
  cont : ∀ z ∈ U, ContinuousOn (Function.uncurry (H z)) (Icc 0 d ×ˢ Icc 0 1)
  analytic : ∀ x ∈ Icc 0 d, ∀ t ∈ Ioc (0:ℝ) 1, AnalyticOnNhd ℂ (fun z => H z x t) U
  bound : ∀ z ∈ U, ∀ x ∈ Icc 0 d, ∀ t ∈ Icc (0:ℝ) 1, ‖H z x t‖ ≤ B

variable {U : Set ℂ} {ω : ℂ → ℂ} {H : ℂ → ℝ → ℝ → ℂ} {d a B W q L N : ℝ}

private theorem integrand_bound (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) {z : ℂ} (hz : z ∈ U) {g : ℝ → ℂ}
    (hg : ∀ x ∈ Icc 0 d, ‖g x‖ ≤ N) {x t : ℝ} (hx : x ∈ Icc 0 d)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖integrand (ω z) (H z) L g x t‖ ≤ B + (W+d*B)*N := by
  have h₁ : -L*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hx.1
  have h₂ : t * Real.exp (-L*x*(1-t)) ≤ 1 :=
    (mul_le_of_le_one_right ht.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr ht.2)))).trans ht.2
  have hb := h.bound z hz _ hx _ (Ioc_subset_Icc_self ht)
  have hn : ‖normalized (ω z) (H z) x t‖ ≤ W + d*B := by
    refine (norm_add_le _ _).trans (add_le_add (h.upper z hz) ?_)
    rw [norm_mul,Complex.norm_of_nonneg hx.1]
    exact mul_le_mul hx.2 hb (norm_nonneg _) h.hd
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr h₁)).trans hb
  · rw [norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg ht.1.le,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) h₂).trans hn)
      (hg _ (mul_mem (Ioc_subset_Icc_self ht) hx)) (norm_nonneg _) ((norm_nonneg _).trans hn)

/-- `lem:flat`. Each weighted step preserves holomorphic dependence
on the parameter for bounded inputs that are continuous on the interval. -/
theorem step_analytic (h : ScalarControl U ω H d a B W q)
    (hL : 0 < L) {G : ℂ → ℝ → ℂ}
    (hc : ∀ z ∈ U, ContinuousOn (G z) (Icc 0 d))
    (hg : ∀ x ∈ Icc 0 d, AnalyticOnNhd ℂ (fun z => G z x) U)
    (hb : ∀ z ∈ U, ∀ x ∈ Icc 0 d, ‖G z x‖ ≤ N)
    (x : ℝ) (hx : x ∈ Icc 0 d) :
    AnalyticOnNhd ℂ (fun z => step (ω z) (H z) L (G z) x) U := by
  refine weighted_analytic h.isOpen h.ha h.omega h.lower
    (f := fun z => integrand (ω z) (H z) L (G z) x) ?_ ?_
    (fun z hz t ht => integrand_bound h hL hz (hb z hz) hx ht)
  · intro z hz
    exact (integrand_continuous _ _ (h.cont z hz) (hc z hz)).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
  · intro t ht z hz
    have hH := h.analytic x hx t ht z hz
    have hN := (h.omega z hz).add ((analyticAt_const (v := (x:ℂ))).mul hH)
    exact (analyticAt_const.mul hH).add ((analyticAt_const.mul hN).mul
      (hg _ (mul_mem (Ioc_subset_Icc_self ht) hx) z hz))

/-- `eq:volterra`. A scalar step with real data carries real inputs
to real outputs, including at the left endpoint. -/
theorem step_real {s : ℂ} {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ} (L : ℝ)
    (hs : s.im = 0)
    (hF : ∀ x ∈ Icc 0 d, ∀ t ∈ Ioc (0:ℝ) 1, (F x t).im = 0)
    (hg : ∀ x ∈ Icc 0 d, (g x).im = 0)
    (x : ℝ) (hx : x ∈ Icc 0 d) : (step s F L g x).im = 0 := by
  rw [← Complex.conj_eq_iff_im,step,intervalIntegral.integral_of_le zero_le_one,← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' := Complex.ofReal_ne_zero.mpr ht.1.ne'
  simp only [integrand,normalized,Complex.cpow_def_of_ne_zero ht',← Complex.ofReal_log ht.1.le,
    map_mul,map_add,map_sub,map_one,← Complex.exp_conj,Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr hs,Complex.conj_eq_iff_im.mpr (hF _ hx t ht),
    Complex.conj_eq_iff_im.mpr (hg _ (mul_mem (Ioc_subset_Icc_self ht) hx))]

end CLRT.Volterra
