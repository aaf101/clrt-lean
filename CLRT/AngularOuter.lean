module

public import CLRT.AngularEstimate
public import CLRT.AngularRegular
public import CLRT.AngularLagIntegralOuter
public import CLRT.FirstLimitCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The integrated endpoint error in `lem:flat`

At a lag ξ the angular estimate loses v U ξ in its exponential rate.
The outer factor pays q ξ and q is at least U.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Kummer
namespace CLRT.Volterra

variable {s L ω : ℂ} {d v a W S ε α q U C : ℝ}

private theorem error_scale {ξ : ℝ} (hv : v ≤ 1) (hU : U ∈ Icc (0:ℝ) q)
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (L : ℂ) (d : ℝ) :
    Real.exp (-q*ξ/2) *
      (C * Real.exp (-(v*U*(L-ξ).re)/2 + C*Real.sqrt U)) ≤
      C * Real.exp (-min (d*q) (v*U*L.re)/2 + C*Real.sqrt q) := by
  rw [mul_left_comm,← Real.exp_add,Complex.sub_re,Complex.ofReal_re,← add_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU.2) hC)
  have h := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hU.1 hv).trans hU.2) hξ
  linarith only [h,min_le_right (d*q) (v*U*L.re)]

private theorem trial_scale (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ)
    (hd : d ∈ Ioo (0:ℝ) 1) (hS : ‖L‖ ≤ S) {ξ : ℝ} (hξ : ξ ∈ Icc 0 d) :
    ‖L-ξ‖ ≤ S+1 ∧
    ‖(L-ξ)*↑(knownCritical n α q)/2‖ ≤ (S+1)*knownCritical n α 0 / 2 := by
  have hu : ‖L-ξ‖ ≤ S+1 := (norm_sub_le _ _).trans (add_le_add hS
    ((Complex.norm_of_nonneg hξ.1).le.trans (hξ.2.trans hd.2.le)))
  refine ⟨hu,?_⟩
  have hp : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  rw [norm_div,norm_mul,Complex.norm_two,Complex.norm_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hu (FirstOrder.cutoff_upper (n+1) hα q) hp.le ((norm_nonneg _).trans hu))
    (by norm_num)


private theorem outer_compare {f g : ℝ → ℂ} (hd : d ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (hω : a ≤ ω.re) (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d))
    (hC : 0 ≤ C) (hb : ∀ ξ ∈ Icc (0:ℝ) d, Real.exp (-q*ξ/2)*‖f ξ-g ξ‖ ≤ C) :
    ‖outer ω q d f - outer ω q d g‖ ≤ C/a := by
  have h := outer_bound (h := fun x => f x-g x) (Ioo_subset_Ioc_self hd) ha hω hC hb
  simp only [outer,mul_sub] at h
  rw [intervalIntegral.integral_sub (outer_integrable q hd.1.le (ha.trans_le hω) hf)
    (outer_integrable q hd.1.le (ha.trans_le hω) hg)] at h
  exact h

/-- `lem:flat`. The ray and contour errors retain the required rate
after integration over the complete offset range. -/
theorem angular_outer (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (he : v*(1+Real.exp ε)<1)
    (hW : 0 ≤ W) (ha : 0 < a) (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s L ω : ℂ}, ‖s+1/2‖ ≤ 1 → -1 < s.re → s.re < 0 →
      d+a ≤ L.re → ‖L‖ ≤ S → a ≤ ω.re →
      ∀ w : ℕ → ℝ → ℂ, (∀ m, ContinuousOn (w m) (Icc 0 d)) →
      (∀ m, ∀ ξ ∈ Icc (0:ℝ) d, ‖w m ξ‖ ≤ W*Real.exp (ε*m)) →
      ∀ q U : ℝ, U ∈ Icc (0:ℝ) q →
        let c := knownCritical n α q
        let g := fun ξ : ℝ => transformed s (L-ξ) c (fun m => w m ξ) v U
        ContinuousOn g (Icc 0 d) →
        ‖outer ω q d (fun ξ => angularIntegral s (L-ξ) c (fun m => w m ξ) v U)
          - outer ω q d g‖ ≤
          K * Real.exp (-min (d*q) (v*U*L.re)/2 + K*Real.sqrt q) / a := by
  have h₀ : 0 < knownCritical n α 0 := FirstOrder.cutoff_positive (n+1) hα 0
  obtain ⟨K,hK,h⟩ := lemma_angular hv.1 he ha (S+1) hW
    (show 0 ≤ (S+1)*knownCritical n α 0/2 by positivity)
  refine ⟨K,hK,?_⟩
  intro s L ω hs hs₀ hs' hl hL hω w hw hw' q U hU c g hg
  refine outer_compare hd ha hω (angularIntegral_continuous hv.1 he hW hs hs₀
    (fun ξ hξ m => hw' m ξ hξ) hw L c U) hg (by positivity) ?_
  intro ξ hξ
  obtain ⟨h₁,h₂⟩ := trial_scale n hα q hd hL hξ
  have hl' : a ≤ (L-ξ).re := by rw [Complex.sub_re,Complex.ofReal_re]; linarith [hξ.2]
  exact (mul_le_mul_of_nonneg_left (h hs hs₀ hs' hl' h₁ h₂
    (fun m => hw' m ξ hξ) U hU.1) (Real.exp_pos _).le).trans
    (error_scale hv.2.le hU hξ.1 hK.le L d)

end CLRT.Volterra
