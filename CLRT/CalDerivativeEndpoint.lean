module

public import CLRT.CalDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Right derivative at zero and derivative on the full calibration domain in `sec:calproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CalDerivative
open Real

open Calibration ProbabilityTheory

variable {n m : ℕ} {c X x y α q : ℝ}


private theorem path_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    let c := knownCritical n α
    let X := fun q => q + c q
    Tendsto (fun q => Mc n (c q) (X q) * a + MX n (c q) (X q) * b)
      (𝓝[>] (0:ℝ)) (𝓝 (Mc n (c 0) (X 0) * a + MX n (c 0) (X 0) * b)) := by
  intro c X
  have hp (q : ℝ) (hq : 0 ≤ q) : 0 < c q := by
    unfold c knownCritical
    rw [max_eq_left hq]
    exact (cutoff_spec (chiCalibration n) hα hq).1
  have hx (q : ℝ) (hq : 0 ≤ q) : 0 < X q := add_pos_of_nonneg_of_pos hq (hp q hq)
  have hc : ContinuousAt c 0 := by
    have h : Continuous c := (cutoff_lipschitz (chiCalibration n) hα).continuousOn.comp_continuous
      (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
    exact h.continuousAt
  let M₀ := fun p : ℝ × ℝ => M (chiCalibration n) p.1 p.2
  let g := fun p => fderiv ℝ M₀ p (a,b)
  have hg : ContinuousAt g (c 0,X 0) :=
    (M_analytic n (hp 0 le_rfl) (hx 0 le_rfl)).fderiv.continuousAt.clm_apply continuousAt_const
  have he (q : ℝ) (hq : 0 ≤ q) :
      g (c q,X q) = Mc n (c q) (X q) * a + MX n (c q) (X q) * b := by
    obtain ⟨L,hd,hL⟩ := M_differential n (hp q hq) (hx q hq)
    exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (a,b)) hd.fderiv).trans (hL a b)
  rw [←he 0 le_rfl]
  have ht : Tendsto (fun q => (c q,X q)) (𝓝[>] (0:ℝ)) (𝓝 (c 0,X 0)) :=
    (hc.prodMk (continuousAt_id.add hc)).continuousWithinAt
  apply (hg.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact he q (le_of_lt hq)

theorem cutoff_right (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    let c := knownCritical n α 0
    HasDerivWithinAt (knownCritical n α) (-MX n c c / (Mc n c c + MX n c c)) (Ici 0) 0 ∧
      derivWithin (knownCritical n α) (Ici 0) 0 ∈ Ioo (-1:ℝ) 0 := by
  intro c
  have hc : 0 < c := by
    unfold c knownCritical
    rw [max_self]
    exact (cutoff_spec (chiCalibration n) hα le_rfl).1
  have ha := (partial_c n hc hc).2
  have hb := (partial_X n hc hc).2
  have he : HasDerivWithinAt (knownCritical n α)
      (-MX n c c / (Mc n c c + MX n c c)) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
      (fun q hq => (cutoff_deriv n hα hq).1.differentiableAt.differentiableWithinAt)
      ?_ self_mem_nhdsWithin ?_
    · have h : Continuous (knownCritical n α) :=
        (cutoff_lipschitz (chiCalibration n) hα).continuousOn.comp_continuous
          (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
      exact h.continuousWithinAt
    have h₁ := path_limit n hα 1 0
    have h₂ := path_limit n hα 0 1
    simp only [mul_one,mul_zero,add_zero,zero_add] at h₁ h₂
    apply (h₂.neg.div (h₁.add h₂) (add_pos ha hb).ne').congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (cutoff_deriv n hα hq).1.deriv.symm
  refine ⟨he,?_⟩
  rw [he.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact ⟨(lt_div_iff₀ (add_pos ha hb)).mpr (by linarith only [ha]),
    div_neg_of_neg_of_pos (neg_neg_of_pos hb) (add_pos ha hb)⟩

end CLRT.CalDerivative
