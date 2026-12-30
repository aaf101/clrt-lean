module

public import CLRT.FavorPrimitiveSlope
public import CLRT.FavorPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential localization of the antiderivative in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real

variable {n : ℕ} {a B d r x z D : ℝ}

private theorem kernel_cont (n : ℕ) (a B d r : ℝ) :
    Continuous (fun x => exp (B*x) * slope n a d r x) := by
  have h := transform_cont (0 : Fin (n+3))
  unfold slope
  fun_prop

private theorem slope_sign (n : ℕ) (h : Range a B d r z D) (hx : x ∈ Icc (-1:ℝ) 1) :
    (0 ≤ x → 0 ≤ exp (B*x) * slope n a d r x) ∧
      (x ≤ 0 → exp (B*x) * slope n a d r x ≤ 0) := by
  have ha := h.positive
  have hr := h.rpos
  have hd : 0 < d := zero_lt_one.trans_le h.band.1
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hf := sphereF_pos (0:Fin (n+3)) (show 0 ≤ a^2*d*(1-x^2) by positivity)
  unfold slope
  constructor
  · intro hx'
    have hs := sinh_nonneg_iff.mpr (show 0 ≤ a*r*x by positivity)
    positivity
  · intro hx'
    have hs := sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hr).le hx')
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
        (by positivity))


private theorem primitive_nonneg (n : ℕ) (h : Range a B d r z D) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ primitive n a B d r x := by
  unfold primitive
  rcases le_total 0 x with he|he
  · exact intervalIntegral.integral_nonneg he fun _ hu =>
      (slope_sign n h ⟨(by linarith [hu.1]),hu.2.trans hx.2⟩).1 hu.1
  rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg he fun _ hu => neg_nonneg.mpr
    ((slope_sign n h ⟨hx.1.trans hu.1,by linarith [hu.2]⟩).2 hu.2)


private theorem exp_interval {B W l u : ℝ} (hB : 0 < B) (hW : 0 ≤ W) :
    (∫ v in l..u, W * exp (B-B/2*(1-v))) ≤ 2*W/B * exp (B-B/2*(1-u)) := by
  let f := fun v => 2*W/B * exp (B-B/2*(1-v))
  have he (v : ℝ) : HasDerivAt f (W * exp (B-B/2*(1-v))) v := by
    have hv := hasDerivAt_id' v
    convert ((((hv.const_sub 1).const_mul (B/2)).const_sub B).exp.const_mul (2*W/B)) using 1
    field_simp
  have hi : Continuous (fun v => W * exp (B-B/2*(1-v))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => he v)
    (hi.intervalIntegrable l u)]
  exact sub_le_self (f u) (by unfold f; positivity)


private theorem integrated_upper {f : ℝ → ℝ} {W : ℝ} (hB : 0 < B) (hW : 0 ≤ W)
    (hc : Continuous f) (hf : ∀ v ∈ Icc (-1:ℝ) 1, |f v| ≤ W * exp (B-B/2*(1-v)))
    (hx : x ∈ Icc (-1:ℝ) 1) :
    (∫ v in (0:ℝ)..x, f v) ≤ 2*W/B * exp (B-B/4*(1-x)) := by
  have he {l u : ℝ} (hl : -1 ≤ l) (hu : u ≤ 1) (hle : l ≤ u)
      (hf' : 1-x ≤ 2*(1-u)) :
      |∫ v in l..u, f v| ≤ 2*W/B * exp (B-B/4*(1-x)) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    have hi : Continuous (fun v => W * exp (B-B/2*(1-v))) := by fun_prop
    refine (intervalIntegral.integral_mono_on hle (hc.norm.intervalIntegrable l u)
      (hi.intervalIntegrable l u) (fun v hv => ?_)).trans ((exp_interval hB hW).trans ?_)
    · rw [Real.norm_eq_abs]
      exact hf v ⟨hl.trans hv.1,hv.2.trans hu⟩
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hf' hB.le]
  apply (le_abs_self _).trans
  rcases le_total 0 x with h|h
  · exact he (by norm_num) hx.2 h (by linarith [hx.2])
  · rw [intervalIntegral.integral_symm,abs_neg]
    exact he hx.1 zero_le_one h (by linarith [hx.1])


private theorem primitive_lower (n : ℕ) (h : Range a B d r z D) (hx : x ∈ Icc (-1:ℝ) 1)
    (he : B*(1-x) ≤ 1) :
    (exp (-2) / (2 * exp (D+2*z) * ((n:ℝ)+1))) * (a*sinh (a*z)*exp B/B) ≤
      primitive n a B d r x := by
  have hb := h.bpos
  have hl : (0:ℝ) ≤ 1-2/B := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith [h.base]))
  have hm : 1-2/B ≤ 1-1/B := sub_le_sub_left (div_le_div_of_nonneg_right
    (by norm_num : (1:ℝ) ≤ 2) hb.le) _
  have hu : 1-1/B ≤ x := sub_le_comm.mpr ((le_div_iff₀' hb).mpr he)
  let C := exp (-2) / (2 * exp (D+2*z) * ((n:ℝ)+1))
  let A := a*sinh (a*z)
  let f := fun v => exp (B*v) * slope n a d r v
  have ht : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact (slope_sign n h ⟨by linarith [hv.1],hv.2.trans hx.2⟩).1 hv.1.le
  have hi : Continuous f := kernel_cont _ _ _ _ _
  apply le_trans _ (intervalIntegral.integral_mono_interval hl hm hu ht
    (hi.intervalIntegrable _ _))
  apply le_trans _ (intervalIntegral.integral_mono_on hm
    (intervalIntegrable_const (c := C*A*exp B)) (hi.intervalIntegrable _ _) (fun v hv =>
      slope_lower n h ⟨hv.1,hv.2.trans (hu.trans hx.2)⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold C A
  exact le_of_eq (by ring)


/-- `sec:angular`. The antiderivative is nonnegative and exponentially
localized about 1. Its size is bounded below on the smaller cap. -/
theorem primitive_bounds (n : ℕ) {z D : ℝ} (hz : 0 < z) (hD : 0 < D) :
    ∃ c C γ L : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < L ∧
      ∀ a B d r x : ℝ, 0 < a → L ≤ B → a^2 ≤ 18*B →
        d ∈ Icc (1:ℝ) 2 → |r-z| ≤ D/B → x ∈ Icc (-1:ℝ) 1 →
        let J := a * sinh (a*z) * exp B / B
        0 ≤ primitive n a B d r x ∧
        primitive n a B d r x ≤ C*J*exp (-γ*B*(1-x)) ∧
        (B*(1-x) ≤ 1 → c*J ≤ primitive n a B d r x) := by
  refine ⟨exp (-2)/(2*exp (D+2*z)*((n:ℝ)+1)),2*(4*exp (D+2*z)*exp 36),1/4,
    18+2*(D+2*z)/z,by positivity,by positivity,by norm_num,by positivity,?_⟩
  intro a B d r x ha hB haB hd hr hx J
  have h := primitive_range hz hD ha hB haB hd hr
  have hs := sinh_pos_iff.mpr (mul_pos ha hz)
  refine ⟨primitive_nonneg n h hx,?_,primitive_lower n h hx⟩
  refine (integrated_upper h.bpos (by positivity : 0 ≤
    (4*exp (D+2*z)*exp 36) * (a*sinh (a*z))) (kernel_cont n a B d r)
      (fun _ => slope_upper n h haB) hx).trans_eq ?_
  unfold J
  rw [show B-B/4*(1-x) = B + -(1/4)*B*(1-x) by ring,Real.exp_add B]
  ring

end CLRT.Favor
