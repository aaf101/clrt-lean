module
public import CLRT.SmallShiftTaylorBound
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix J.6. Taylor interpolation at small shifts. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace CLRT.Upper.SmallShift


open Rates FirstOrder

def height (f : ℝ → ℝ) := sSup ((fun x => |f x|) '' Icc (-2:ℝ) 2)

theorem height_le {f : ℝ → ℝ} {M : ℝ}
    (h : ∀ x ∈ Icc (-2:ℝ) 2, |f x| ≤ M) : height f ≤ M := by
  unfold height
  refine csSup_le ⟨|f 0|,0,by norm_num,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

/-- The direct small-shift bound for the actual gain. For each fixed m
the same constant applies to all feasible tests, levels, dimensions,
directions and second means. The exponent on H approaches one as m grows. -/
theorem gain_estimate (m : ℕ) (hm : 2 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
      {ψ : Test (Columns (n+2))}, feasible C n hα ψ →
      ∀ (b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 →
      let f := fun x : ℝ => gain (columnsLaw (x • u) (b • u)) ψ (clrtLevel n hα).1
      let H := height f
      H ∈ Icc (0:ℝ) 1 ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
      (∀ x ∈ Icc (-1:ℝ) 1, |deriv (deriv f) x| ≤ K * H^((1:ℝ)-2/m)) ∧
      ∀ a : ℝ, |a| ≤ 1 → f a ≤ (K * H^((1:ℝ)-2/m)/2) * a^2 := by
  obtain ⟨K,hK,hp⟩ := interpolation m hm
  refine ⟨K,hK,?_⟩
  intro C n α hα ψ hψ b u hu f H
  have hzero : f 0 = 0 := by simpa only [f,zero_smul] using feasible_null hψ (b • u)
  have hn (x : ℝ) : 0 ≤ f x := feasible_nonneg hψ x b u hu
  have h1 (x : ℝ) : |f x| ≤ 1 := (abs_le.mpr (gain_mem _ _ _))
  have hb (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 2) : |f x| ≤ H := by
    refine le_csSup ⟨1,?_⟩ ⟨x,hx,rfl⟩
    rintro _ ⟨y,_,rfl⟩
    exact h1 y
  have hH : H ∈ Icc (0:ℝ) 1 :=
    ⟨(abs_nonneg _).trans (hb 0 (by norm_num)),height_le fun x _ => h1 x⟩
  obtain ⟨hf,hd⟩ := derivative_bound u hu b ψ (clrtLevel n hα).1
  have hs := hp f H hf (hd m) hH hb
  obtain ⟨hdz,hq⟩ := quadratic hf hn hzero hs
  exact ⟨hH,hzero,hdz,by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hs,hq⟩

end CLRT.Upper.SmallShift

