module

public import CLRT.Continuity
public import CLRT.PlugOne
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

/-- Gaussian subexperiment for `sec:plugone`. The first column has
mean a u and arbitrary positive scale σ. The independent second column
has fixed mean v and identity covariance. -/
def law (u v : Fin k → ℝ) (p : ℝ × ℝ) : Measure (Columns k) :=
  (columnsLaw ((p.1/p.2) • u) v).map (fun x => (p.2 • x.1,x.2))

instance (u v : Fin k → ℝ) (p : ℝ × ℝ) : IsProbabilityMeasure (law u v p) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop :
    AEMeasurable (fun x : Columns k => (p.2 • x.1,x.2)) (columnsLaw ((p.1/p.2) • u) v))).mpr
      inferInstance

theorem law_eq (u v : Fin k → ℝ) (a : ℝ) (hσ : 0 < σ) :
    law u v (a,σ) =
      (columnsLaw 0 0).map (fun p => (a • u + σ • p.1,v+p.2)) := by
  have hm (w : Fin k → ℝ) :
      MeasurePreserving (fun s => w+s) (gaussian 0) (gaussian w) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian _⟩
  have hp := (hm ((a/σ) • u)).prod (hm v)
  unfold law columnsLaw
  dsimp only
  rw [← hp.map_eq,Measure.map_map (by fun_prop) hp.measurable]
  congr 1
  funext ⟨X,Y⟩
  simp only [Function.comp_apply,Prod.map_apply,smul_add,smul_smul,
    mul_div_cancel₀ _ hσ.ne']

theorem law_one (u v : Fin k → ℝ) (a : ℝ) :
    law u v (a,1) = columnsLaw (a • u) v := by
  simp [law]

def ratio (u : Fin k → ℝ) (c : ℝ) : Test (Columns k) where
  reject p := if c * sqrt (colSq p.1) < |colDot u p.1| then 1 else 0
  measurable := Measurable.ite (measurableSet_lt (by unfold colSq; fun_prop)
    (by unfold colDot; fun_prop)) measurable_const measurable_const
  bounds _ := by split <;> simp

theorem ratio_binary (u : Fin k → ℝ) (c : ℝ) : (ratio u c).Binary := by
  intro p
  simp only [ratio]
  split <;> simp

theorem law_continuous (u v : Fin k → ℝ) (τ : Test (Columns k)) (σ : ℝ) :
    Continuous (fun a => power (law u v) τ (a,σ)) := by
  let τ' : Test (Columns k) := ⟨fun p => τ.reject (σ • p.1,p.2),
    τ.measurable.comp (by fun_prop : Measurable (fun p : Columns k => (σ • p.1,p.2))),
    fun _ => τ.bounds _⟩
  have hc := (continuous_power τ').comp
    (show Continuous (fun a : ℝ => ((a/σ) • u,v)) by fun_prop)
  simp only [power,law,integral_map_of_stronglyMeasurable
    (by fun_prop : Measurable (fun p : Columns k => (σ • p.1,p.2))) τ.measurable.stronglyMeasurable]
  exact hc

theorem law_tie (u v : Fin k → ℝ) {φ ψ : Test (Columns k)}
    (hn : power (law u v) ψ (0,σ) ≤ power (law u v) φ (0,σ))
    (ha : ∀ a : ℝ, a ≠ 0 → power (law u v) φ (a,σ) ≤ power (law u v) ψ (a,σ)) :
    power (law u v) ψ (0,σ) = power (law u v) φ (0,σ) := by
  apply le_antisymm hn
  exact le_of_tendsto_of_tendsto
    ((law_continuous u v φ σ).continuousWithinAt (x := 0) (s := {0}ᶜ))
    ((law_continuous u v ψ σ).continuousWithinAt (x := 0) (s := {0}ᶜ))
    (eventually_mem_nhdsWithin.mono fun a ha' => ha a ha')

end CLRT.PlugOne

