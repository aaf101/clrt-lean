module

public import CLRT.AngularLagIntegralTriangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform coefficient cancellation after grouping by the common lag in `lem:flat`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Volterra

variable {ω : ℂ} {a q d E ξ : ℝ} {g b m : ℝ → ℂ} {L : ℝ → ℝ → ℂ}

private theorem lag_bound {u v : ℝ} {F : ℝ → ℂ} (hu : u ≤ v)
    (h : ∀ r ∈ Icc u v, Real.exp (-q*(ξ+r)/2) * ‖F r‖ ≤ E) :
    Real.exp (-q*ξ/2) * ‖∫ r in u..v, (Real.exp (-q*r/2):ℂ) * F r‖ ≤ E*(v-u) := by
  rw [← Complex.norm_of_nonneg (Real.exp_pos _).le, ← norm_mul,
    ← intervalIntegral.integral_const_mul, ← abs_of_nonneg (sub_nonneg.mpr hu)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hu]
  intro r hr
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
    show -q*ξ/2 + -q*r/2 = -q*(ξ+r)/2 by ring]
  exact h r (Ioc_subset_Icc_self hr)

private theorem lag_error (hξ : ξ ∈ Icc (0:ℝ) d) (hq : 0 ≤ q)
    (hm : ContinuousOn m (Icc 0 d))
    (hL : ContinuousOn (Function.uncurry L) (Icc 0 d ×ˢ Icc 0 d))
    (h₁ : ‖(g ξ - b ξ - ∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ)*L ξ r)*m ξ‖ ≤ E)
    (h₂ : ∀ r ∈ Icc (0:ℝ) (d-ξ), Real.exp (-q*(ξ+r)/2) * ‖L ξ r*(m ξ-m (ξ+r))‖ ≤ E)
    (h₃ : ∀ r ∈ Icc (d-ξ) d, Real.exp (-q*(ξ+r)/2) * ‖L ξ r*m ξ‖ ≤ E) :
    Real.exp (-q*ξ/2) * ‖(g ξ-b ξ) * m ξ -
      ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * (L ξ r * m (ξ+r))‖ ≤ (1+d)*E := by
  let F (r : ℝ) := (Real.exp (-q*r/2):ℂ) * L ξ r
  let W (r : ℝ) := (Real.exp (-q*r/2):ℂ) * (L ξ r * m (ξ+r))
  have hd := sub_nonneg.mpr hξ.2
  have ht := sub_le_self d hξ.1
  have hc : ContinuousOn F (Icc 0 d) :=
    ContinuousOn.mul (by fun_prop) (hL.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hr => ⟨hξ,hr⟩))
  have hi : IntervalIntegrable F volume 0 (d-ξ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact hc.mono (Icc_subset_Icc_right ht)
  have hj : IntervalIntegrable F volume (d-ξ) d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hc.mono (Icc_subset_Icc_left hd)
  have hk : IntervalIntegrable W volume 0 (d-ξ) := by
    have hx : ContinuousOn (fun r => m (ξ+r)) (uIcc (0:ℝ) (d-ξ)) := by
      rw [uIcc_of_le hd]
      exact hm.comp (continuous_const.add continuous_id').continuousOn
        (fun r hr => ⟨add_nonneg hξ.1 hr.1,by change ξ+r ≤ d; linarith [hr.2]⟩)
    simpa only [F,W,mul_assoc] using hi.mul_continuousOn hx
  have hu := lag_bound hd h₂
  have hv := lag_bound ht h₃
  have hw : Real.exp (-q*ξ/2) * ‖(g ξ-b ξ - ∫ r in (0:ℝ)..d, F r)*m ξ‖ ≤ E := by
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h₁
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hq) hξ.1) (by norm_num))

  have he : (g ξ-b ξ) * m ξ - (∫ r in (0:ℝ)..d-ξ, W r) =
      (g ξ-b ξ - ∫ r in (0:ℝ)..d, F r)*m ξ +
      (∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * (L ξ r * (m ξ - m (ξ+r)))) +
      (∫ r in d-ξ..d, (Real.exp (-q*r/2):ℂ) * (L ξ r * m ξ)) := by
    have he₁ (r : ℝ) : (Real.exp (-q*r/2):ℂ) * (L ξ r * (m ξ - m (ξ+r))) =
        F r * m ξ - W r := by unfold F W; ring
    have he₂ (r : ℝ) : (Real.exp (-q*r/2):ℂ) * (L ξ r * m ξ) = F r * m ξ :=
      (mul_assoc _ _ _).symm
    simp_rw [he₁, he₂]
    rw [intervalIntegral.integral_sub (hi.mul_const _) hk,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add_adjacent_intervals hi hj]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (Real.exp_pos _).le).trans ?_
  rw [mul_add, mul_add]
  exact (add_le_add (add_le_add hw hu) hv).trans_eq (by ring)

/-- `lem:flat`. Integrating a single angular coefficient eliminates
the common-lag terms. The three hypotheses bound the error in the
Laplace expansion, the change in multiplier on the triangle and the
omitted part of the square, respectively. -/
theorem outer_cancellation (hd : d ∈ Ioc (0:ℝ) 1) (hq : 0 ≤ q)
    (ha : 0 < a) (hω : a ≤ ω.re) (hE : 0 ≤ E)
    (hg : ContinuousOn g (Icc 0 d)) (hb : ContinuousOn b (Icc 0 d))
    (hm : ContinuousOn m (Icc 0 d))
    (hL : ContinuousOn (Function.uncurry L) (Icc 0 d ×ˢ Icc 0 d))
    (he : ∀ x ∈ Icc (0:ℝ) d, b x + (x:ℂ) *
      (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1)*L (t*x) ((1-t)*x)) = 0)
    (h₁ : ∀ ξ ∈ Icc (0:ℝ) d,
      ‖(g ξ - b ξ - ∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ)*L ξ r)*m ξ‖ ≤ E)
    (h₂ : ∀ ξ ∈ Icc (0:ℝ) d, ∀ r ∈ Icc (0:ℝ) (d-ξ),
      Real.exp (-q*(ξ+r)/2) * ‖L ξ r*(m ξ-m (ξ+r))‖ ≤ E)
    (h₃ : ∀ ξ ∈ Icc (0:ℝ) d, ∀ r ∈ Icc (d-ξ) d,
      Real.exp (-q*(ξ+r)/2) * ‖L ξ r*m ξ‖ ≤ E) :
    ‖outer ω q d (fun ξ => g ξ*m ξ)‖ ≤ (1+2*d)*E/a := by
  have hd' := hd.1
  rw [outer_cancel_exact q hd'.le (ha.trans_le hω) hg hb hm hL he]
  apply outer_bound hd ha hω (by positivity)
  intro ξ hξ
  exact (lag_error hξ hq hm hL (h₁ ξ hξ) (h₂ ξ hξ) (h₃ ξ hξ)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hE)

end CLRT.Volterra
