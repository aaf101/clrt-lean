module

public import CLRT.PlugRoots
public import CLRT.PlugSizeCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

open FirstOrder PlugRaw
variable {γ : ℝ}

def margin (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (K : Mat) :=
  score m K - cutoff hγ n (nuisance m K)

theorem cutoff_cont (n : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) : Continuous (cutoff hγ n) :=
  continuous_iff_continuousAt.mpr fun _ =>
    PlugSize.critical_tendsto n (r:=⟨γ,hγ⟩) tendsto_const_nhds tendsto_id

theorem margin_measurable (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) : Measurable (margin n m hγ) := by
  have h := (cutoff_cont n hγ).measurable
  unfold margin nuisance score hi lo gramMinus gramPlus spectral
  fun_prop

def matrixRule (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) : Test Mat where
  reject K := if 0 < margin n m hγ K then 1 else 0
  measurable := Measurable.ite (measurableSet_lt measurable_const (margin_measurable n m hγ))
    measurable_const measurable_const
  bounds K := by split <;> simp

theorem matrixRule_eq (n : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (p : Columns (n+1) × Columns m) (hp : scatter p.2 ∈ pd) :
    (baseRule n m hγ).reject p = (matrixRule n m hγ).reject (gram p) := by
  obtain ⟨hL,hq⟩ := plugin_scores hm p hp
  simp only [baseRule,matrixRule,margin,sub_pos]
  exact (level_reject n hγ (PlugSize.plugin p).1 (PlugSize.plugin p).2).trans (by rw [hL,hq])

theorem margin_cont (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (hk : K ∈ domain) :
    ContinuousAt (margin n m hγ) K := by
  have ht := (domain_roots.mp hk).2
  have hx := (diag_order K).2.trans_lt ht
  have hy := (roots_order K).trans_lt ht
  have h₁ : Continuous hi := by unfold hi gramPlus; fun_prop
  have h₂ : Continuous lo := by unfold lo gramMinus gramPlus; fun_prop
  have h (f : Mat → ℝ) (hf : Continuous f) (hh : f K < 1) :
      ContinuousAt (fun T => spectral m (f T)) K :=
    (continuousAt_const.mul hf.continuousAt).div (continuousAt_const.sub hf.continuousAt)
      (sub_pos.mpr hh).ne'
  have hs : ContinuousAt (score m) K :=
    (h _ continuous_fst hx).sub (h lo h₂ hy)
  have hn : ContinuousAt (nuisance m) K := (h hi h₁ ht).sub hs
  exact hs.sub ((cutoff_cont n hγ).continuousAt.comp hn)

end CLRT.Plug
