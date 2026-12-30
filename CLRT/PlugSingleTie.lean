module

public import CLRT.PlugSingleMixture
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Topology Filter
namespace CLRT.PlugOne
open Conditional (gaussian)
variable {n k : ℕ} {a t h c σ : ℝ}

private theorem axis_zero (n : ℕ) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ X ∂gaussian (0 : Fin (n+1) → ℝ), |X 0| ≠ c*sqrt (colSq X) := by
  let w : Fin (n+1) → ℝ := fun i => ((if i=0 then 1 else 0)-c^2)/(1-c^2)
  have hp : 0 < 1-c^2 := by nlinarith only [hc.1,hc.2]
  have hw : w 0 = 1 := by simp [w,hp.ne']
  filter_upwards [Conditional.boundary_null w hw 0] with X hX
  have he : Conditional.quadratic w Function.eval X =
      ((X 0)^2 - c^2 * colSq X) / (1-c^2) := by
    simp only [Conditional.quadratic,w,Function.eval,div_mul_eq_mul_div,← Finset.sum_div,
      sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,colSq]
    simp [ite_mul]
  intro hx
  have hh := congrArg (fun x : ℝ => x^2) hx
  simp only [sq_abs,mul_pow,sq_sqrt (show 0 ≤ colSq X from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  exact hX (by rw [he,hh,sub_self,zero_div])

theorem boundary_zero (j : Fin k) (u v : Fin k → ℝ) (hu : colSq u = 1)
    (hc : c ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ p ∂columnsLaw 0 v, |colDot u p.1| ≠ c*sqrt (colSq p.1) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e : Fin (n+1) → ℝ := Pi.single 0 1
    obtain ⟨H,hH⟩ := rotate_exists u e (by rw [hu];simp [e,colSq,Pi.single_apply,ite_pow])
    have hm : MeasurePreserving (rotate H) (gaussian 0) (gaussian 0) :=
      ⟨rotate_measurable H,rotate_gaussian H⟩
    refine (Measure.quasiMeasurePreserving_fst
      (μ := gaussian (0 : Fin (n+1) → ℝ)) (ν := gaussian v)).ae
      (p := fun X => |colDot u X| ≠ c * sqrt (colSq X))
      ((hm.quasiMeasurePreserving.ae (axis_zero n hc)).mono fun X hX => ?_)
    have hs : colSq (rotate H X) = colSq X := by
      simpa only [colSq,colDot,sq] using rotate_dot H X X
    have he : colDot u X = rotate H X 0 := by
      rw [← rotate_dot H,hH]
      simp [e,colDot,Pi.single_apply,ite_mul]
    change |colDot u X| ≠ c * sqrt (colSq X)
    rw [he,← hs]
    exact hX

/-- Null power ties for every scale and comparison at a single pair of
opposite alternatives determine the entire test up to null sets. -/
theorem unique_of_ties (j : Fin k) (u v : Fin k → ℝ) (hu : colSq u = 1)
    (hc : c ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns k)) (hh : 0 < h)
    (hn : ∀ σ : ℝ, 0 < σ → power (law u v) ψ (0,σ) = power (law u v) (ratio u c) (0,σ))
    (hp : power (law u v) (ratio u c) (h,1) ≤ power (law u v) ψ (h,1))
    (hm : power (law u v) (ratio u c) (-h,1) ≤ power (law u v) ψ (-h,1)) :
    ψ.reject =ᵐ[columnsLaw 0 0] (ratio u c).reject := by
  have hac : columnsLaw (k := k) 0 0 ≪ columnsLaw 0 v :=
    (Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)
  have hq := moving_cutoff_unique (P := columnsLaw 0 v) hh (show (0:ℝ) < 1 from zero_lt_one) hc.1.le (fun p => sqrt (colSq p.1))
    (fun p => colDot u p.1) (by unfold colSq; fun_prop) (fun _ => sqrt_nonneg _)
    (ratio u c) ψ (fun _ => rfl) (boundary_zero j u v hu hc)
    (lr_integrable u v h) (cutoff_integrable v h c) (scale_tie j u v hn)
    (mixture_gain u v hu hp hm)
  exact hac.ae_le hq

end CLRT.PlugOne

