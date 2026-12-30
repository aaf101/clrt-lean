module
public import CLRT.KummerMellinSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The unique crossing in the real Mellin integral of `sec:logproof`. -/
@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CLRT.Kummer.Mellin
variable {s x : ℝ}

theorem ratio_anti : StrictAntiOn (fun b : ℝ => tanh b / b) (Ioi 0) := by
  simp_rw [tanh_eq_sinh_div_cosh,div_div]
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact continuous_sinh.continuousOn.div
      (continuous_cosh.mul continuous_id).continuousOn
      fun b hb => mul_ne_zero (cosh_pos b).ne' (ne_of_gt hb)
  intro b hb
  have hb' : 0 < b := interior_subset hb
  have hd : HasDerivAt (fun b => sinh b / (cosh b * b)) _ b := (hasDerivAt_sinh b).div ((hasDerivAt_cosh b).mul (hasDerivAt_id' b))
    (mul_ne_zero (cosh_pos b).ne' hb'.ne')
  rw [hd.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hi := self_lt_sinh_iff.mpr (by positivity : 0 < 2*b)
  rw [sinh_two_mul] at hi
  nlinarith [congrArg (· * b) (cosh_sq b)]

private def logShape (x t : ℝ) := log (cosh (2 * √(x*t))) - t

private theorem continuous_logShape (x : ℝ) : Continuous (logShape x) := by
  exact ((continuous_cosh.comp (by fun_prop :
    Continuous (fun t : ℝ => 2 * √(x*t)))).log (fun _ => (cosh_pos _).ne')).sub continuous_id

private theorem log_deriv (hx : 0 < x) {t : ℝ} (ht : 0 < t) :
    deriv (logShape x) t = 2*x*(tanh (2*√(x*t))/(2*√(x*t))) - 1 := by
  have h := ((((hasDerivAt_id' t).const_mul x).sqrt
    (mul_pos hx ht).ne').const_mul 2).cosh
  have hd : HasDerivAt (logShape x) _ t := (h.log (cosh_pos _).ne').sub (hasDerivAt_id' t)
  rw [hd.deriv,
    tanh_eq_sinh_div_cosh]
  field_simp


private theorem concavity (hx : 0 < x) : StrictConcaveOn ℝ (Ici 0) (logShape x) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuous_logShape x).continuousOn ?_
  rw [interior_Ici]
  intro b hb c hc hbc
  rw [log_deriv hx hb,log_deriv hx hc]
  apply sub_lt_sub_right
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact ratio_anti (mul_pos two_pos (sqrt_pos.mpr (mul_pos hx hb)))
    (mul_pos two_pos (sqrt_pos.mpr (mul_pos hx hc)))
    (mul_lt_mul_of_pos_left (sqrt_lt_sqrt (mul_pos hx hb).le
      (mul_lt_mul_of_pos_left hbc hx)) two_pos)

private theorem shape_exp (x t : ℝ) : shape x t = exp (logShape x t) - 1 := by
  unfold shape logShape
  rw [sub_eq_neg_add (log _) t,exp_add,exp_log (cosh_pos _)]


private theorem zero_exists (hx : 1/2 < x) : ∃ c > 0, logShape x c = 0 := by
  have hx' : 0 < x := by linarith
  let t := (2*x-1)/(4*x)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hlt : t < 1 := by unfold t; rw [div_lt_iff₀ (by positivity)]; linarith
  have he : t * (4*x) = 2*x-1 := div_mul_cancel₀ _ (by positivity)
  have hi : 0 < logShape x t := by
    have ha := add_one_le_exp (-t)
    have hb : (1-t)*(1+2*x*t) > 1 := by
      nlinarith [congrArg (· * t) he,mul_pos ht (by linarith : 0<2*x-1)]
    have hd : 1 + 2*x*t < cosh (2 * √(x*t)) := by
      rw [cosh_two_mul,cosh_sq]
      have hk := self_lt_sinh_iff.mpr (sqrt_pos.mpr (mul_pos hx' ht))
      nlinarith [sq_lt_sq' (by linarith [sqrt_nonneg (x*t)] :
        -sinh (√(x*t)) < √(x*t)) hk, Real.sq_sqrt (mul_pos hx' ht).le]
    apply one_lt_exp_iff.mp
    unfold logShape
    rw [sub_eq_neg_add (log _) t, exp_add,exp_log (cosh_pos _)]
    exact hb.trans ((mul_le_mul_of_nonneg_right (by linarith : 1-t ≤ exp (-t))
      (show 0 ≤ 1 + 2*x*t by positivity)).trans_lt (mul_lt_mul_of_pos_left hd (exp_pos _)))
  have hl : logShape x (4*x) ≤ 0 := by
    apply exp_le_one_iff.mp
    have ht' : 2 * √(x*(4*x)) = 4*x := by
      rw [show x*(4*x) = (2*x)^2 by ring,sqrt_sq (by positivity)]
      ring
    unfold logShape
    rw [ht',exp_sub,exp_log (cosh_pos _),div_le_one (exp_pos _)]
    linarith [cosh_add_sinh (4*x),sinh_pos_iff.mpr (by positivity : 0<4*x)]
  obtain ⟨c,hc,h⟩ := intermediate_value_Icc' (by linarith : t ≤ 4*x)
    (continuous_logShape x).continuousOn (show 0 ∈ Icc _ _ from ⟨hl,hi.le⟩)
  exact ⟨c,ht.trans_le hc.1,h⟩


/-- The sign before weighting changes once, strictly from positive to negative. -/
theorem crossing (hx : 1/2 < x) :
    ∃ c > 0, shape x c = 0 ∧ (∀ t ∈ Ioo (0:ℝ) c, 0 < shape x t) ∧
      (∀ t > c, shape x t < 0) := by
  obtain ⟨c,hc,he⟩ := zero_exists hx
  have h0 : logShape x 0 = 0 := by simp [logShape]
  have hh := concavity (by linarith : 0 < x)
  refine ⟨c,hc,by rw [shape_exp,he,exp_zero,sub_self],?_,?_⟩
  · intro t ht
    have ho := hh.secant_strict_mono (show (0:ℝ)∈Ici 0 from le_rfl) ht.1.le hc.le ht.1.ne' hc.ne' ht.2
    rw [he,h0,sub_zero,zero_div,sub_zero,sub_zero,lt_div_iff₀ ht.1,zero_mul] at ho
    rw [shape_exp,sub_pos,one_lt_exp_iff]
    exact ho
  · intro t ht
    have ha := hc.trans ht
    have ho := hh.secant_strict_mono (show (0:ℝ)∈Ici 0 from le_rfl) hc.le ha.le hc.ne' ha.ne' ht
    rw [he,h0,sub_zero,sub_zero,sub_zero,zero_div,div_lt_iff₀ ha,zero_mul] at ho
    rw [shape_exp,sub_neg,exp_lt_one_iff]
    exact ho

end CLRT.Kummer.Mellin
