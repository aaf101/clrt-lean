module

public import CLRT.AnnulusHullBump
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local differential operators preserving bump weights in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CLRT.Annulus
variable {f g : ℝ → ℝ}

/-- `sec:rapid`, F.2. Higher-order terms in the expansion need a local
finite differential representation only for the relevant input weights. -/
structure Differential (G : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  support : ∀ f, RegularBump f → Function.support (G f) ⊆ Icc (1:ℝ) 2
  expansion : ∃ N : ℕ, ∃ g : ℕ → ℝ → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (g i) (Ioo (1/2:ℝ) 3)) ∧
    ∀ f, RegularBump f → ∀ x ∈ Icc (1:ℝ) 2,
      G f x = ∑ i ∈ Finset.range N, g i x * iteratedDeriv i f x

theorem Differential.regular {G : (ℝ → ℝ) → ℝ → ℝ} (hG : Differential G)
    (hf : RegularBump f) : RegularBump (G f) := by
  obtain ⟨N,g,hg,he⟩ := hG.expansion
  let A (x : ℝ) := ∑ i ∈ Finset.range N, g i x * iteratedDeriv i f x
  have hA : RegularBump A := regular_sum (f:=fun i x => g i x * iteratedDeriv i f x)
    _ (fun i _ => (hf.iterated i).mul (hg i))
  have heq : G f = A := by
    ext x
    by_cases hx : x ∈ Icc (1:ℝ) 2
    · exact he f hf x hx
    have hn : G f x = 0 := Function.notMem_support.mp (fun ht => hx (hG.support f hf ht))
    exact hn.trans (Function.notMem_support.mp (fun ht => hx (hA.support ht))).symm
  rwa [heq]


/-- `sec:rapid`, F.2. A fixed linear combination of admissible corrections
retains the same regularity and localization. -/
theorem regular_linear {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    {u : ι → ℝ → ℝ} (hu : ∀ i, RegularBump (u i)) (a : ℝ) :
    RegularBump (fun x => L (fun i => u i x) a) := by
  classical
  have he : (fun x => L (fun i => u i x) a) =
      fun x => ∑ i, L (Pi.single i 1) a * u i x := by
    ext x
    have hx : (fun i => u i x) = ∑ i, u i x • (Pi.single i 1 : ι → ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [hx,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact regular_sum (f:=fun i x => L (Pi.single i 1) a * u i x) _
    (fun i _ => (hu i).const_mul _)

end CLRT.Annulus
